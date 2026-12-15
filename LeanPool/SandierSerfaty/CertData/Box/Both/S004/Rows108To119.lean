/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 108–119

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_108_0 : bothSeg evalE (oGrid.idx 108) (oGrid.dm 108) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 108) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3516621787146907046942900131159004675720821979976567906552588256108441478124⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_108_400 : bothSeg evalE (oGrid.idx 108) (oGrid.dm 108) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 108) oGrid.kl oGrid.kr 400 400 ⟨false,
  3516621787146907046942900131159004675720821979976567906552588256108441478124⟩ ⟨false, 0⟩ ⟨false,
  5678015809640932311893156304241649266004743096284808808641901531545973863184⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_108_800 : bothSeg evalE (oGrid.idx 108) (oGrid.dm 108) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 108) oGrid.kl oGrid.kr 400 800 ⟨false,
  5678015809640932311893156304241649266004743096284808808641901531545973863184⟩ ⟨false, 0⟩ ⟨false,
  6487675614302484177043182401950323296161792245907273511564743074083966038018⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_108_1200 : bothSeg evalE (oGrid.idx 108) (oGrid.dm 108) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 108) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6487675614302484177043182401950323296161792245907273511564743074083966038018⟩ ⟨false, 0⟩ ⟨false,
  6624103911914479808439911198112285499896894258632718563892556183621969323914⟩ ⟨false,
  571564160562888961408506182319502944299141453995183946431573766506266120⟩ = true := by
  decide +kernel

theorem b_108_1600 : bothSeg evalE (oGrid.idx 108) (oGrid.dm 108) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 108) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6624103911914479808439911198112285499896894258632718563892556183621969323914⟩ ⟨false,
  571564160562888961408506182319502944299141453995183946431573766506266120⟩ ⟨false,
  6442023213487325755225358694851110543183023470836149742991880728226098862812⟩ ⟨false,
  182913531538496242100078396233927756369796304868187947198167619009341643958⟩ = true := by
  decide +kernel

theorem b_108_2000 : bothSeg evalE (oGrid.idx 108) (oGrid.dm 108) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 108) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6442023213487325755225358694851110543183023470836149742991880728226098862812⟩ ⟨false,
  182913531538496242100078396233927756369796304868187947198167619009341643958⟩ ⟨false,
  6384621057504893889963695800945947109400098433662631945815259054556569533000⟩ ⟨false,
  241028864768549748478751541255194728247785780650365015936914960527075525860⟩ = true := by
  decide +kernel

theorem b_108_2400 : bothLoop evalE (oGrid.idx 108) (oGrid.dm 108) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 108) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6384621057504893889963695800945947109400098433662631945815259054556569533000⟩ ⟨false,
  241028864768549748478751541255194728247785780650365015936914960527075525860⟩ = true := by
  decide +kernel

theorem o_row_108 : oGrid.row evalE 108 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_108_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_108_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_108_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_108_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_108_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_108_2000).1
    (bothLoop_sound b_108_2400).1))))))

theorem n_row_108 : nGrid.row evalE 108 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_108_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_108_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_108_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_108_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_108_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_108_2000).2 (bothLoop_sound b_108_2400).2))))))

theorem b_109_0 : bothSeg evalE (oGrid.idx 109) (oGrid.dm 109) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 109) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3503670813501594079716333816152268074707602651344132145964247158828886673020⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_109_400 : bothSeg evalE (oGrid.idx 109) (oGrid.dm 109) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 109) oGrid.kl oGrid.kr 400 400 ⟨false,
  3503670813501594079716333816152268074707602651344132145964247158828886673020⟩ ⟨false, 0⟩ ⟨false,
  5657300051692436754805610067981314207216058351317723215094351020233964477214⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_109_800 : bothSeg evalE (oGrid.idx 109) (oGrid.dm 109) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 109) oGrid.kl oGrid.kr 400 800 ⟨false,
  5657300051692436754805610067981314207216058351317723215094351020233964477214⟩ ⟨false, 0⟩ ⟨false,
  6463890383559719177819091621939081094641539033356393426704932374566028405628⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_109_1200 : bothSeg evalE (oGrid.idx 109) (oGrid.dm 109) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 109) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6463890383559719177819091621939081094641539033356393426704932374566028405628⟩ ⟨false, 0⟩ ⟨false,
  6599429297937772590491105500699950192730815930200898214254767430412002647492⟩ ⟨false,
  638124691623689748217842087851797554109116959711921681202644765246350882⟩ = true := by
  decide +kernel

theorem b_109_1600 : bothSeg evalE (oGrid.idx 109) (oGrid.dm 109) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 109) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6599429297937772590491105500699950192730815930200898214254767430412002647492⟩ ⟨false,
  638124691623689748217842087851797554109116959711921681202644765246350882⟩ ⟨false,
  6417268258235014755115442419601238252618754853978235780255219285551346636472⟩ ⟨false,
  183060688470314712463435048419424044706537128016193507446591902935370943758⟩ = true := by
  decide +kernel

theorem b_109_2000 : bothSeg evalE (oGrid.idx 109) (oGrid.dm 109) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 109) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6417268258235014755115442419601238252618754853978235780255219285551346636472⟩ ⟨false,
  183060688470314712463435048419424044706537128016193507446591902935370943758⟩ ⟨false,
  6360207304576944888932861478732996048569981142399354845662640096129138111896⟩ ⟨false,
  240836216005650347526036990578457955859039620779053845297332849302063231312⟩ = true := by
  decide +kernel

theorem b_109_2400 : bothLoop evalE (oGrid.idx 109) (oGrid.dm 109) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 109) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6360207304576944888932861478732996048569981142399354845662640096129138111896⟩ ⟨false,
  240836216005650347526036990578457955859039620779053845297332849302063231312⟩ = true := by
  decide +kernel

theorem o_row_109 : oGrid.row evalE 109 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_109_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_109_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_109_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_109_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_109_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_109_2000).1
    (bothLoop_sound b_109_2400).1))))))

theorem n_row_109 : nGrid.row evalE 109 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_109_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_109_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_109_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_109_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_109_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_109_2000).2 (bothLoop_sound b_109_2400).2))))))

theorem b_110_0 : bothSeg evalE (oGrid.idx 110) (oGrid.dm 110) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 110) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3490758338360394029710875869386436006316985239891018609613149634310445448906⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_110_400 : bothSeg evalE (oGrid.idx 110) (oGrid.dm 110) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 110) oGrid.kl oGrid.kr 400 400 ⟨false,
  3490758338360394029710875869386436006316985239891018609613149634310445448906⟩ ⟨false, 0⟩ ⟨false,
  5636642529064348699273274870413939757362961592106770176182858323624972929404⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_110_800 : bothSeg evalE (oGrid.idx 110) (oGrid.dm 110) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 110) oGrid.kl oGrid.kr 400 800 ⟨false,
  5636642529064348699273274870413939757362961592106770176182858323624972929404⟩ ⟨false, 0⟩ ⟨false,
  6440169792547737746828477626101495470003749772252071606508366289129865502248⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_110_1200 : bothSeg evalE (oGrid.idx 110) (oGrid.dm 110) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 110) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6440169792547737746828477626101495470003749772252071606508366289129865502248⟩ ⟨false, 0⟩ ⟨false,
  6574817329123299727604611202232415359518053002676178878187394354469849072064⟩ ⟨false,
  709120891582511751114030295172551880371199012062484054631767472585277876⟩ = true := by
  decide +kernel

theorem b_110_1600 : bothSeg evalE (oGrid.idx 110) (oGrid.dm 110) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 110) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6574817329123299727604611202232415359518053002676178878187394354469849072064⟩ ⟨false,
  709120891582511751114030295172551880371199012062484054631767472585277876⟩ ⟨false,
  6392581757945015991221258287201242071425439817942118944095009445740009265806⟩ ⟨false,
  183206972454594977121815417138584952132751882030787853640617257169179432696⟩ = true := by
  decide +kernel

theorem b_110_2000 : bothSeg evalE (oGrid.idx 110) (oGrid.dm 110) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 110) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6392581757945015991221258287201242071425439817942118944095009445740009265806⟩ ⟨false,
  183206972454594977121815417138584952132751882030787853640617257169179432696⟩ ⟨false,
  6335859836140560412322835485970227430506465516317536707446980239132363000224⟩ ⟨false,
  240645090749545128590375502375197496486139236682233743745787444033564303010⟩ = true := by
  decide +kernel

theorem b_110_2400 : bothLoop evalE (oGrid.idx 110) (oGrid.dm 110) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 110) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6335859836140560412322835485970227430506465516317536707446980239132363000224⟩ ⟨false,
  240645090749545128590375502375197496486139236682233743745787444033564303010⟩ = true := by
  decide +kernel

theorem o_row_110 : oGrid.row evalE 110 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_110_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_110_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_110_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_110_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_110_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_110_2000).1
    (bothLoop_sound b_110_2400).1))))))

theorem n_row_110 : nGrid.row evalE 110 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_110_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_110_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_110_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_110_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_110_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_110_2000).2 (bothLoop_sound b_110_2400).2))))))

theorem b_111_0 : bothSeg evalE (oGrid.idx 111) (oGrid.dm 111) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 111) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3477884270927252960661542212235874056569219471780832640001921891107804356780⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_111_400 : bothSeg evalE (oGrid.idx 111) (oGrid.dm 111) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 111) oGrid.kl oGrid.kr 400 400 ⟨false,
  3477884270927252960661542212235874056569219471780832640001921891107804356780⟩ ⟨false, 0⟩ ⟨false,
  5616043146227815709323266366613492989415064572799622804735464102905494135474⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_111_800 : bothSeg evalE (oGrid.idx 111) (oGrid.dm 111) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 111) oGrid.kl oGrid.kr 400 800 ⟨false,
  5616043146227815709323266366613492989415064572799622804735464102905494135474⟩ ⟨false, 0⟩ ⟨false,
  6416513740791178557077304909462853513068175514411579826749003166911062137556⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_111_1200 : bothSeg evalE (oGrid.idx 111) (oGrid.dm 111) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 111) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6416513740791178557077304909462853513068175514411579826749003166911062137556⟩ ⟨false, 0⟩ ⟨false,
  6550267869038942281260282137672335562822808435999854468099161388032659581540⟩ ⟨false,
  784597785963336579762676895718260019667562485016707217440953538015787176⟩ = true := by
  decide +kernel

theorem b_111_1600 : bothSeg evalE (oGrid.idx 111) (oGrid.dm 111) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 111) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6550267869038942281260282137672335562822808435999854468099161388032659581540⟩ ⟨false,
  784597785963336579762676895718260019667562485016707217440953538015787176⟩ ⟨false,
  6367963552217989648988719603319345952443514265450694532258118015295865752060⟩ ⟨false,
  183352322297840495725290724834336882196610396931046342617532377575393477852⟩ = true := by
  decide +kernel

theorem b_111_2000 : bothSeg evalE (oGrid.idx 111) (oGrid.dm 111) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 111) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6367963552217989648988719603319345952443514265450694532258118015295865752060⟩ ⟨false,
  183352322297840495725290724834336882196610396931046342617532377575393477852⟩ ⟨false,
  6311578487691413255573488089813380678911544881957682366375386451628549890234⟩ ⟨false,
  240455005852774338812124905114033543569151465992619631462821467589946507368⟩ = true := by
  decide +kernel

theorem b_111_2400 : bothLoop evalE (oGrid.idx 111) (oGrid.dm 111) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 111) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6311578487691413255573488089813380678911544881957682366375386451628549890234⟩ ⟨false,
  240455005852774338812124905114033543569151465992619631462821467589946507368⟩ = true := by
  decide +kernel

theorem o_row_111 : oGrid.row evalE 111 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_111_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_111_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_111_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_111_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_111_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_111_2000).1
    (bothLoop_sound b_111_2400).1))))))

theorem n_row_111 : nGrid.row evalE 111 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_111_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_111_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_111_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_111_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_111_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_111_2000).2 (bothLoop_sound b_111_2400).2))))))

theorem b_112_0 : bothSeg evalE (oGrid.idx 112) (oGrid.dm 112) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 112) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3465048541908582332140834374649507793952872879523875622721166052215170883690⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_112_400 : bothSeg evalE (oGrid.idx 112) (oGrid.dm 112) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 112) oGrid.kl oGrid.kr 400 400 ⟨false,
  3465048541908582332140834374649507793952872879523875622721166052215170883690⟩ ⟨false, 0⟩ ⟨false,
  5595501849535268406685716034538818573305218427544502020904467174342113050510⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_112_800 : bothSeg evalE (oGrid.idx 112) (oGrid.dm 112) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 112) oGrid.kl oGrid.kr 400 800 ⟨false,
  5595501849535268406685716034538818573305218427544502020904467174342113050510⟩ ⟨false, 0⟩ ⟨false,
  6392922227264370271551760557638511876522303783428331488329047077507047783776⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_112_1200 : bothSeg evalE (oGrid.idx 112) (oGrid.dm 112) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 112) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6392922227264370271551760557638511876522303783428331488329047077507047783776⟩ ⟨false, 0⟩ ⟨false,
  6525780767643923111989878798838852003177311846396393180127056772859768312278⟩ ⟨false,
  864717370325040552396697359190030279321512125787847301295342449278197514⟩ = true := by
  decide +kernel

theorem b_112_1600 : bothSeg evalE (oGrid.idx 112) (oGrid.dm 112) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 112) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6525780767643923111989878798838852003177311846396393180127056772859768312278⟩ ⟨false,
  864717370325040552396697359190030279321512125787847301295342449278197514⟩ ⟨false,
  6343413819703860613548459525386830468370449870449276510660950523598985055282⟩ ⟨false,
  183495895033823695743585858589708771308489770525608370986506684307834156952⟩ = true := by
  decide +kernel

theorem b_112_2000 : bothSeg evalE (oGrid.idx 112) (oGrid.dm 112) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 112) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6343413819703860613548459525386830468370449870449276510660950523598985055282⟩ ⟨false,
  183495895033823695743585858589708771308489770525608370986506684307834156952⟩ ⟨false,
  6287363440814543440159846617766627128326532738419958138846463210815159652784⟩ ⟨false,
  240265538898909351856688715419530043686521932604183435488576169833057035380⟩ = true := by
  decide +kernel

theorem b_112_2400 : bothLoop evalE (oGrid.idx 112) (oGrid.dm 112) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 112) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6287363440814543440159846617766627128326532738419958138846463210815159652784⟩ ⟨false,
  240265538898909351856688715419530043686521932604183435488576169833057035380⟩ = true := by
  decide +kernel

theorem o_row_112 : oGrid.row evalE 112 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_112_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_112_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_112_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_112_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_112_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_112_2000).1
    (bothLoop_sound b_112_2400).1))))))

theorem n_row_112 : nGrid.row evalE 112 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_112_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_112_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_112_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_112_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_112_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_112_2000).2 (bothLoop_sound b_112_2400).2))))))

theorem b_113_0 : bothSeg evalE (oGrid.idx 113) (oGrid.dm 113) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 113) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3452251052535886921244897487290456031539361049277787443965461641058097163842⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_113_400 : bothSeg evalE (oGrid.idx 113) (oGrid.dm 113) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 113) oGrid.kl oGrid.kr 400 400 ⟨false,
  3452251052535886921244897487290456031539361049277787443965461641058097163842⟩ ⟨false, 0⟩ ⟨false,
  5575018410747997106741315459247223880687672840044400943963360794670269055752⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_113_800 : bothSeg evalE (oGrid.idx 113) (oGrid.dm 113) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 113) oGrid.kl oGrid.kr 400 800 ⟨false,
  5575018410747997106741315459247223880687672840044400943963360794670269055752⟩ ⟨false, 0⟩ ⟨false,
  6369394984213523811579254043858310122036298660455078097376664609192786892544⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_113_1200 : bothSeg evalE (oGrid.idx 113) (oGrid.dm 113) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 113) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6369394984213523811579254043858310122036298660455078097376664609192786892544⟩ ⟨false, 0⟩ ⟨false,
  6501355671123198300990356550142931925285301707067637520205561357733746312416⟩ ⟨false,
  949549510330637810169878220933860301376937417104693289720075441916934986⟩ = true := by
  decide +kernel

theorem b_113_1600 : bothSeg evalE (oGrid.idx 113) (oGrid.dm 113) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 113) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6501355671123198300990356550142931925285301707067637520205561357733746312416⟩ ⟨false,
  949549510330637810169878220933860301376937417104693289720075441916934986⟩ ⟨false,
  6318932176476413927820807632797460210551339731551311313520064957809031138708⟩ ⟨false,
  183637800729266590634515787275259525275142267135117276192788726474527324292⟩ = true := by
  decide +kernel

theorem b_113_2000 : bothSeg evalE (oGrid.idx 113) (oGrid.dm 113) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 113) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6318932176476413927820807632797460210551339731551311313520064957809031138708⟩ ⟨false,
  183637800729266590634515787275259525275142267135117276192788726474527324292⟩ ⟨false,
  6263214343254028993806885356945916671305299269581760610327413073769466438768⟩ ⟨false,
  240076348664688933051176905815171498463192943534094283645979101781082956988⟩ = true := by
  decide +kernel

theorem b_113_2400 : bothLoop evalE (oGrid.idx 113) (oGrid.dm 113) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 113) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6263214343254028993806885356945916671305299269581760610327413073769466438768⟩ ⟨false,
  240076348664688933051176905815171498463192943534094283645979101781082956988⟩ = true := by
  decide +kernel

theorem o_row_113 : oGrid.row evalE 113 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_113_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_113_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_113_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_113_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_113_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_113_2000).1
    (bothLoop_sound b_113_2400).1))))))

theorem n_row_113 : nGrid.row evalE 113 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_113_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_113_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_113_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_113_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_113_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_113_2000).2 (bothLoop_sound b_113_2400).2))))))

theorem b_114_0 : bothSeg evalE (oGrid.idx 114) (oGrid.dm 114) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 114) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3439491726792956858505008017518031415984494803011763197723640781415634213370⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_114_400 : bothSeg evalE (oGrid.idx 114) (oGrid.dm 114) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 114) oGrid.kl oGrid.kr 400 400 ⟨false,
  3439491726792956858505008017518031415984494803011763197723640781415634213370⟩ ⟨false, 0⟩ ⟨false,
  5554592744980669987021571552023027398182507817495702949098073828914572340468⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_114_800 : bothSeg evalE (oGrid.idx 114) (oGrid.dm 114) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 114) oGrid.kl oGrid.kr 400 800 ⟨false,
  5554592744980669987021571552023027398182507817495702949098073828914572340468⟩ ⟨false, 0⟩ ⟨false,
  6345931911788741697772237634663873277190941314009101092884844630466363299118⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_114_1200 : bothSeg evalE (oGrid.idx 114) (oGrid.dm 114) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 114) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6345931911788741697772237634663873277190941314009101092884844630466363299118⟩ ⟨false, 0⟩ ⟨false,
  6476992377864516558323376267359848021929460129467123206296048474004548660898⟩ ⟨false,
  1039191905388634777427139797429490230202442130539446141529143901006505636⟩ = true := by
  decide +kernel

theorem b_114_1600 : bothSeg evalE (oGrid.idx 114) (oGrid.dm 114) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 114) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6476992377864516558323376267359848021929460129467123206296048474004548660898⟩ ⟨false,
  1039191905388634777427139797429490230202442130539446141529143901006505636⟩ ⟨false,
  6294518369720578133077037996876736654959417302510117926403171287321868930156⟩ ⟨false,
  183778225812065622167787904753584714366520544673100408842072313332271940084⟩ = true := by
  decide +kernel

theorem b_114_2000 : bothSeg evalE (oGrid.idx 114) (oGrid.dm 114) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 114) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6294518369720578133077037996876736654959417302510117926403171287321868930156⟩ ⟨false,
  183778225812065622167787904753584714366520544673100408842072313332271940084⟩ ⟨false,
  6239130928206862676855336276541769233560687159944685143967895449880570516984⟩ ⟨false,
  239888009452649940944192839486635853585914391295398182892204893334477318898⟩ = true := by
  decide +kernel

theorem b_114_2400 : bothLoop evalE (oGrid.idx 114) (oGrid.dm 114) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 114) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6239130928206862676855336276541769233560687159944685143967895449880570516984⟩ ⟨false,
  239888009452649940944192839486635853585914391295398182892204893334477318898⟩ = true := by
  decide +kernel

theorem o_row_114 : oGrid.row evalE 114 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_114_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_114_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_114_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_114_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_114_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_114_2000).1
    (bothLoop_sound b_114_2400).1))))))

theorem n_row_114 : nGrid.row evalE 114 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_114_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_114_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_114_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_114_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_114_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_114_2000).2 (bothLoop_sound b_114_2400).2))))))

theorem b_115_0 : bothSeg evalE (oGrid.idx 115) (oGrid.dm 115) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 115) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3426770423529014699620801721028194946006968592546183205506039611197196967762⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_115_400 : bothSeg evalE (oGrid.idx 115) (oGrid.dm 115) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 115) oGrid.kl oGrid.kr 400 400 ⟨false,
  3426770423529014699620801721028194946006968592546183205506039611197196967762⟩ ⟨false, 0⟩ ⟨false,
  5534224720247329343845507819725181717099557995171226758567819162407570399170⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_115_800 : bothSeg evalE (oGrid.idx 115) (oGrid.dm 115) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 115) oGrid.kl oGrid.kr 400 800 ⟨false,
  5534224720247329343845507819725181717099557995171226758567819162407570399170⟩ ⟨false, 0⟩ ⟨false,
  6322532922814729585577466019804413487646986160790979863686107921627684073316⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_115_1200 : bothSeg evalE (oGrid.idx 115) (oGrid.dm 115) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 115) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6322532922814729585577466019804413487646986160790979863686107921627684073316⟩ ⟨false, 0⟩ ⟨false,
  6452690734638038652950234449494963245090465597721219421604339443233515184306⟩ ⟨false,
  1133937048775988131010803390845330428970568976292936281368520732762400192⟩ = true := by
  decide +kernel

theorem b_115_1600 : bothSeg evalE (oGrid.idx 115) (oGrid.dm 115) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 115) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6452690734638038652950234449494963245090465597721219421604339443233515184306⟩ ⟨false,
  1133937048775988131010803390845330428970568976292936281368520732762400192⟩ ⟨false,
  6270172500037110535352245169866089474577470479751209995422136285771660145512⟩ ⟨false,
  183917885901828035268380336707587300836535990652484553267845139860200603042⟩ = true := by
  decide +kernel

theorem b_115_2000 : bothSeg evalE (oGrid.idx 115) (oGrid.dm 115) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 115) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6270172500037110535352245169866089474577470479751209995422136285771660145512⟩ ⟨false,
  183917885901828035268380336707587300836535990652484553267845139860200603042⟩ ⟨false,
  6215113321675897426778148367001347570031560293503836120756606951245265011920⟩ ⟨false,
  239700858955194111468240776030179352264377105563854563333878748785801566216⟩ = true := by
  decide +kernel

theorem b_115_2400 : bothLoop evalE (oGrid.idx 115) (oGrid.dm 115) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 115) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6215113321675897426778148367001347570031560293503836120756606951245265011920⟩ ⟨false,
  239700858955194111468240776030179352264377105563854563333878748785801566216⟩ = true := by
  decide +kernel

theorem o_row_115 : oGrid.row evalE 115 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_115_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_115_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_115_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_115_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_115_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_115_2000).1
    (bothLoop_sound b_115_2400).1))))))

theorem n_row_115 : nGrid.row evalE 115 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_115_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_115_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_115_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_115_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_115_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_115_2000).2 (bothLoop_sound b_115_2400).2))))))

theorem b_116_0 : bothSeg evalE (oGrid.idx 116) (oGrid.dm 116) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 116) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3414087074444276842763212198874732097092445410350695911319103822057167121328⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_116_400 : bothSeg evalE (oGrid.idx 116) (oGrid.dm 116) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 116) oGrid.kl oGrid.kr 400 400 ⟨false,
  3414087074444276842763212198874732097092445410350695911319103822057167121328⟩ ⟨false, 0⟩ ⟨false,
  5513914220943956415636251771214016991239048336321969504526160464537917549754⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_116_800 : bothSeg evalE (oGrid.idx 116) (oGrid.dm 116) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 116) oGrid.kl oGrid.kr 400 800 ⟨false,
  5513914220943956415636251771214016991239048336321969504526160464537917549754⟩ ⟨false, 0⟩ ⟨false,
  6299197877165119262116917167120767224409012251152173751608942666711811583966⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_116_1200 : bothSeg evalE (oGrid.idx 116) (oGrid.dm 116) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 116) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6299197877165119262116917167120767224409012251152173751608942666711811583966⟩ ⟨false, 0⟩ ⟨false,
  6428450473830083325418519490839512851539306050799687334086883331314620737612⟩ ⟨false,
  1233844206508382462976243038726096061130949160817702815010476492849899364⟩ = true := by
  decide +kernel

theorem b_116_1600 : bothSeg evalE (oGrid.idx 116) (oGrid.dm 116) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 116) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6428450473830083325418519490839512851539306050799687334086883331314620737612⟩ ⟨false,
  1233844206508382462976243038726096061130949160817702815010476492849899364⟩ ⟨false,
  6245894430470702090143981799200906154859446790811243049423302429864903882300⟩ ⟨false,
  184056722951054555316010170253942205165050591830677607875285958284196411718⟩ = true := by
  decide +kernel

theorem b_116_2000 : bothSeg evalE (oGrid.idx 116) (oGrid.dm 116) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 116) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6245894430470702090143981799200906154859446790811243049423302429864903882300⟩ ⟨false,
  184056722951054555316010170253942205165050591830677607875285958284196411718⟩ ⟨false,
  6191161422565348526683209413633232416559559918918738636472155589054328536382⟩ ⟨false,
  239515133993308109180575215060751359816646334919059787486412190162817853180⟩ = true := by
  decide +kernel

theorem b_116_2400 : bothLoop evalE (oGrid.idx 116) (oGrid.dm 116) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 116) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6191161422565348526683209413633232416559559918918738636472155589054328536382⟩ ⟨false,
  239515133993308109180575215060751359816646334919059787486412190162817853180⟩ = true := by
  decide +kernel

theorem o_row_116 : oGrid.row evalE 116 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_116_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_116_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_116_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_116_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_116_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_116_2000).1
    (bothLoop_sound b_116_2400).1))))))

theorem n_row_116 : nGrid.row evalE 116 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_116_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_116_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_116_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_116_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_116_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_116_2000).2 (bothLoop_sound b_116_2400).2))))))

theorem b_117_0 : bothSeg evalE (oGrid.idx 117) (oGrid.dm 117) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 117) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3401441532348133588421008932236225946024019847771619235399924545126053792612⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_117_400 : bothSeg evalE (oGrid.idx 117) (oGrid.dm 117) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 117) oGrid.kl oGrid.kr 400 400 ⟨false,
  3401441532348133588421008932236225946024019847771619235399924545126053792612⟩ ⟨false, 0⟩ ⟨false,
  5493661074453821099035040305710638990847755613642925449887330024072996489796⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_117_800 : bothSeg evalE (oGrid.idx 117) (oGrid.dm 117) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 117) oGrid.kl oGrid.kr 400 800 ⟨false,
  5493661074453821099035040305710638990847755613642925449887330024072996489796⟩ ⟨false, 0⟩ ⟨false,
  6275926591645260981199634419217973931026012236351416084520231191206719579262⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_117_1200 : bothSeg evalE (oGrid.idx 117) (oGrid.dm 117) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 117) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6275926591645260981199634419217973931026012236351416084520231191206719579262⟩ ⟨false, 0⟩ ⟨false,
  6404271394846190365296658872621334416162689340499459966476561335838282445032⟩ ⟨false,
  1338807991309127893153297283622703517246546879023951022320748314176725496⟩ = true := by
  decide +kernel

theorem b_117_1600 : bothSeg evalE (oGrid.idx 117) (oGrid.dm 117) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 117) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6404271394846190365296658872621334416162689340499459966476561335838282445032⟩ ⟨false,
  1338807991309127893153297283622703517246546879023951022320748314176725496⟩ ⟨false,
  6221683903466921940349110546445338460166950853499138162532693570337215457708⟩ ⟨false,
  184193970751049937582968258617280417548457651082068878741270133608729717890⟩ = true := by
  decide +kernel

theorem b_117_2000 : bothSeg evalE (oGrid.idx 117) (oGrid.dm 117) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 117) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6221683903466921940349110546445338460166950853499138162532693570337215457708⟩ ⟨false,
  184193970751049937582968258617280417548457651082068878741270133608729717890⟩ ⟨false,
  6167274961970772198853943130106795804873798700524816233813235156285945884180⟩ ⟨false,
  239329857532543662001900816926565645557428202049895235239115246811433598470⟩ = true := by
  decide +kernel

theorem b_117_2400 : bothLoop evalE (oGrid.idx 117) (oGrid.dm 117) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 117) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6167274961970772198853943130106795804873798700524816233813235156285945884180⟩ ⟨false,
  239329857532543662001900816926565645557428202049895235239115246811433598470⟩ = true := by
  decide +kernel

theorem o_row_117 : oGrid.row evalE 117 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_117_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_117_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_117_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_117_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_117_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_117_2000).1
    (bothLoop_sound b_117_2400).1))))))

theorem n_row_117 : nGrid.row evalE 117 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_117_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_117_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_117_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_117_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_117_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_117_2000).2 (bothLoop_sound b_117_2400).2))))))

theorem b_118_0 : bothSeg evalE (oGrid.idx 118) (oGrid.dm 118) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 118) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3388833707573362382795729397311972417209949573829750070650228655235308108302⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_118_400 : bothSeg evalE (oGrid.idx 118) (oGrid.dm 118) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 118) oGrid.kl oGrid.kr 400 400 ⟨false,
  3388833707573362382795729397311972417209949573829750070650228655235308108302⟩ ⟨false, 0⟩ ⟨false,
  5473465103886922999333571823951187822004921474995681367451600771803785460470⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_118_800 : bothSeg evalE (oGrid.idx 118) (oGrid.dm 118) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 118) oGrid.kl oGrid.kr 400 800 ⟨false,
  5473465103886922999333571823951187822004921474995681367451600771803785460470⟩ ⟨false, 0⟩ ⟨false,
  6252718915028167180307850962391724814042310547071906067015661863858288560314⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_118_1200 : bothSeg evalE (oGrid.idx 118) (oGrid.dm 118) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 118) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6252718915028167180307850962391724814042310547071906067015661863858288560314⟩ ⟨false, 0⟩ ⟨false,
  6380153192903482406198620176458403316214433232299359569687799797570812349306⟩ ⟨false,
  1448970970456428502302949987279302365884799830012826155952679889922397842⟩ = true := by
  decide +kernel

theorem b_118_1600 : bothSeg evalE (oGrid.idx 118) (oGrid.dm 118) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 118) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6380153192903482406198620176458403316214433232299359569687799797570812349306⟩ ⟨false,
  1448970970456428502302949987279302365884799830012826155952679889922397842⟩ ⟨false,
  6197540772398118049200715878500607300933501879815023359542729106195290965402⟩ ⟨false,
  184329655151819506434952625783005987603934946329211605387303046674468467068⟩ = true := by
  decide +kernel

theorem b_118_2000 : bothSeg evalE (oGrid.idx 118) (oGrid.dm 118) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 118) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6197540772398118049200715878500607300933501879815023359542729106195290965402⟩ ⟨false,
  184329655151819506434952625783005987603934946329211605387303046674468467068⟩ ⟨false,
  6143453810240155418799187651823411794333024637999567482510226097485251686650⟩ ⟨false,
  239145062913888396062936585491024900586537751816251021651328301630723108968⟩ = true := by
  decide +kernel

theorem b_118_2400 : bothLoop evalE (oGrid.idx 118) (oGrid.dm 118) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 118) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6143453810240155418799187651823411794333024637999567482510226097485251686650⟩ ⟨false,
  239145062913888396062936585491024900586537751816251021651328301630723108968⟩ = true := by
  decide +kernel

theorem o_row_118 : oGrid.row evalE 118 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_118_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_118_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_118_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_118_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_118_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_118_2000).1
    (bothLoop_sound b_118_2400).1))))))

theorem n_row_118 : nGrid.row evalE 118 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_118_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_118_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_118_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_118_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_118_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_118_2000).2 (bothLoop_sound b_118_2400).2))))))

theorem b_119_0 : bothSeg evalE (oGrid.idx 119) (oGrid.dm 119) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 119) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3376263493891856895221831447014925932906629853567912394048533596241915513536⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_119_400 : bothSeg evalE (oGrid.idx 119) (oGrid.dm 119) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 119) oGrid.kl oGrid.kr 400 400 ⟨false,
  3376263493891856895221831447014925932906629853567912394048533596241915513536⟩ ⟨false, 0⟩ ⟨false,
  5453326220935351890296993661425990755139009164665415870161290160064500186278⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_119_800 : bothSeg evalE (oGrid.idx 119) (oGrid.dm 119) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 119) oGrid.kl oGrid.kr 400 800 ⟨false,
  5453326220935351890296993661425990755139009164665415870161290160064500186278⟩ ⟨false, 0⟩ ⟨false,
  6229574750412019752990076374896041664478947059300162507196656248012063263388⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_119_1200 : bothSeg evalE (oGrid.idx 119) (oGrid.dm 119) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 119) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6229574750412019752990076374896041664478947059300162507196656248012063263388⟩ ⟨false, 0⟩ ⟨false,
  6356095748627515494632673561123278088943939020105600939677294874460671644084⟩ ⟨false,
  1564359073811616337941257024561189204533623743273375722417753768469952450⟩ = true := by
  decide +kernel

theorem b_119_1600 : bothSeg evalE (oGrid.idx 119) (oGrid.dm 119) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 119) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6356095748627515494632673561123278088943939020105600939677294874460671644084⟩ ⟨false,
  1564359073811616337941257024561189204533623743273375722417753768469952450⟩ ⟨false,
  6173464970708676161548239045491174099730136322741687324408876504969355807604⟩ ⟨false,
  184463754023904798165730595716786824287436283124182228124115907905625834368⟩ = true := by
  decide +kernel

theorem b_119_2000 : bothSeg evalE (oGrid.idx 119) (oGrid.dm 119) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 119) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6173464970708676161548239045491174099730136322741687324408876504969355807604⟩ ⟨false,
  184463754023904798165730595716786824287436283124182228124115907905625834368⟩ ⟨false,
  6119697932835361093544917243747062574361780789594161873218115795593966424676⟩ ⟨false,
  238960877217793338151769805666348042533734071351552324876680720666248187782⟩ = true := by
  decide +kernel

theorem b_119_2400 : bothLoop evalE (oGrid.idx 119) (oGrid.dm 119) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 119) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6119697932835361093544917243747062574361780789594161873218115795593966424676⟩ ⟨false,
  238960877217793338151769805666348042533734071351552324876680720666248187782⟩ = true := by
  decide +kernel

theorem o_row_119 : oGrid.row evalE 119 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_119_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_119_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_119_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_119_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_119_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_119_2000).1
    (bothLoop_sound b_119_2400).1))))))

theorem n_row_119 : nGrid.row evalE 119 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_119_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_119_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_119_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_119_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_119_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_119_2000).2 (bothLoop_sound b_119_2400).2))))))

end SandierSerfaty.CertData.Box
