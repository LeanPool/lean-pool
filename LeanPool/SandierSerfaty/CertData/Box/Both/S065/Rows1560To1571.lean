/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1560–1571

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1560_0 : bothSeg evalE (oGrid.idx 1560) (oGrid.dm 1560) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1560) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77432603029188990700935753317707378380583599536645993447868143366350863528⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1560_400 : bothSeg evalE (oGrid.idx 1560) (oGrid.dm 1560) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1560) oGrid.kl oGrid.kr 400 400 ⟨false,
  77432603029188990700935753317707378380583599536645993447868143366350863528⟩ ⟨false, 0⟩ ⟨false,
  138976061731293684920018844250905188239656219387366415965672551416136309932⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1560_800 : bothSeg evalE (oGrid.idx 1560) (oGrid.dm 1560) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1560) oGrid.kl oGrid.kr 400 800 ⟨false,
  138976061731293684920018844250905188239656219387366415965672551416136309932⟩ ⟨false, 0⟩ ⟨false,
  220628768834760675933152215854553039322270424348671927030668013884206687472⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1560_1200 : bothSeg evalE (oGrid.idx 1560) (oGrid.dm 1560) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1560) oGrid.kl oGrid.kr 400 1200 ⟨false,
  220628768834760675933152215854553039322270424348671927030668013884206687472⟩ ⟨false, 0⟩ ⟨false,
  347476788575601828155535545334370404625043951491752912427370884885264165386⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1560_1600 : bothSeg evalE (oGrid.idx 1560) (oGrid.dm 1560) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1560) oGrid.kl oGrid.kr 400 1600 ⟨false,
  347476788575601828155535545334370404625043951491752912427370884885264165386⟩ ⟨false, 0⟩ ⟨false,
  522928339018043886834109641591696549586318215903367633803837589875875833030⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1560_2000 : bothSeg evalE (oGrid.idx 1560) (oGrid.dm 1560) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1560) oGrid.kl oGrid.kr 400 2000 ⟨false,
  522928339018043886834109641591696549586318215903367633803837589875875833030⟩ ⟨false, 0⟩ ⟨false,
  745677998064980582548628656481357947033863560286505420882809051060787042224⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1560_2400 : bothLoop evalE (oGrid.idx 1560) (oGrid.dm 1560) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1560) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  745677998064980582548628656481357947033863560286505420882809051060787042224⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1560 : oGrid.row evalE 1560 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1560_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1560_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1560_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1560_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1560_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1560_2000).1
    (bothLoop_sound b_1560_2400).1))))))

theorem n_row_1560 : nGrid.row evalE 1560 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1560_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1560_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1560_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1560_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1560_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1560_2000).2 (bothLoop_sound b_1560_2400).2))))))

theorem b_1561_0 : bothSeg evalE (oGrid.idx 1561) (oGrid.dm 1561) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1561) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77304875797040924994259395147132311769923065220119261630112341403787231148⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1561_400 : bothSeg evalE (oGrid.idx 1561) (oGrid.dm 1561) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1561) oGrid.kl oGrid.kr 400 400 ⟨false,
  77304875797040924994259395147132311769923065220119261630112341403787231148⟩ ⟨false, 0⟩ ⟨false,
  138724649482485933321804632663459494147858165830817503483833478511322476922⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1561_800 : bothSeg evalE (oGrid.idx 1561) (oGrid.dm 1561) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1561) oGrid.kl oGrid.kr 400 800 ⟨false,
  138724649482485933321804632663459494147858165830817503483833478511322476922⟩ ⟨false, 0⟩ ⟨false,
  220720990861837660823194713689488795051644163101217776346426369523193809956⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1561_1200 : bothSeg evalE (oGrid.idx 1561) (oGrid.dm 1561) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1561) oGrid.kl oGrid.kr 400 1200 ⟨false,
  220720990861837660823194713689488795051644163101217776346426369523193809956⟩ ⟨false, 0⟩ ⟨false,
  347874385566685605265308129279790664751392995976806716826515548115018248032⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1561_1600 : bothSeg evalE (oGrid.idx 1561) (oGrid.dm 1561) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1561) oGrid.kl oGrid.kr 400 1600 ⟨false,
  347874385566685605265308129279790664751392995976806716826515548115018248032⟩ ⟨false, 0⟩ ⟨false,
  523594789797973978742176262583450513456327288393747026847982356407337180104⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1561_2000 : bothSeg evalE (oGrid.idx 1561) (oGrid.dm 1561) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1561) oGrid.kl oGrid.kr 400 2000 ⟨false,
  523594789797973978742176262583450513456327288393747026847982356407337180104⟩ ⟨false, 0⟩ ⟨false,
  746583768387645355087775445568935180968167605172640449211427740754641476328⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1561_2400 : bothLoop evalE (oGrid.idx 1561) (oGrid.dm 1561) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1561) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  746583768387645355087775445568935180968167605172640449211427740754641476328⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1561 : oGrid.row evalE 1561 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1561_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1561_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1561_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1561_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1561_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1561_2000).1
    (bothLoop_sound b_1561_2400).1))))))

theorem n_row_1561 : nGrid.row evalE 1561 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1561_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1561_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1561_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1561_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1561_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1561_2000).2 (bothLoop_sound b_1561_2400).2))))))

theorem b_1562_0 : bothSeg evalE (oGrid.idx 1562) (oGrid.dm 1562) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1562) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77162558028024731083866357097851049345420955295702015943030951341189339132⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1562_400 : bothSeg evalE (oGrid.idx 1562) (oGrid.dm 1562) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1562) oGrid.kl oGrid.kr 400 400 ⟨false,
  77162558028024731083866357097851049345420955295702015943030951341189339132⟩ ⟨false, 0⟩ ⟨false,
  138466081882030423611132049761669260063919962852313555004577991329622743070⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1562_800 : bothSeg evalE (oGrid.idx 1562) (oGrid.dm 1562) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1562) oGrid.kl oGrid.kr 400 800 ⟨false,
  138466081882030423611132049761669260063919962852313555004577991329622743070⟩ ⟨false, 0⟩ ⟨false,
  220806290795086316553725410835497266804512164577225641372964307512938714766⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1562_1200 : bothSeg evalE (oGrid.idx 1562) (oGrid.dm 1562) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1562) oGrid.kl oGrid.kr 400 1200 ⟨false,
  220806290795086316553725410835497266804512164577225641372964307512938714766⟩ ⟨false, 0⟩ ⟨false,
  348265038511726831454166588444194640394227888130207221039683510662081324944⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1562_1600 : bothSeg evalE (oGrid.idx 1562) (oGrid.dm 1562) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1562) oGrid.kl oGrid.kr 400 1600 ⟨false,
  348265038511726831454166588444194640394227888130207221039683510662081324944⟩ ⟨false, 0⟩ ⟨false,
  524254306374987170948337791181089944824507750202914441803672032601929738036⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1562_2000 : bothSeg evalE (oGrid.idx 1562) (oGrid.dm 1562) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1562) oGrid.kl oGrid.kr 400 2000 ⟨false,
  524254306374987170948337791181089944824507750202914441803672032601929738036⟩ ⟨false, 0⟩ ⟨false,
  747482632501665218229075832294119864158018474462780208844104263663090786632⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1562_2400 : bothLoop evalE (oGrid.idx 1562) (oGrid.dm 1562) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1562) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  747482632501665218229075832294119864158018474462780208844104263663090786632⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1562 : oGrid.row evalE 1562 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1562_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1562_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1562_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1562_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1562_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1562_2000).1
    (bothLoop_sound b_1562_2400).1))))))

theorem n_row_1562 : nGrid.row evalE 1562 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1562_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1562_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1562_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1562_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1562_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1562_2000).2 (bothLoop_sound b_1562_2400).2))))))

theorem b_1563_0 : bothSeg evalE (oGrid.idx 1563) (oGrid.dm 1563) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1563) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77005902059042472233522128258313590571893845667194021250926587490514024718⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1563_400 : bothSeg evalE (oGrid.idx 1563) (oGrid.dm 1563) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1563) oGrid.kl oGrid.kr 400 400 ⟨false,
  77005902059042472233522128258313590571893845667194021250926587490514024718⟩ ⟨false, 0⟩ ⟨false,
  138200811889092402627877253312154457315164385480797485904221899667427231252⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1563_800 : bothSeg evalE (oGrid.idx 1563) (oGrid.dm 1563) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1563) oGrid.kl oGrid.kr 400 800 ⟨false,
  138200811889092402627877253312154457315164385480797485904221899667427231252⟩ ⟨false, 0⟩ ⟨false,
  220885089135874055626779193979779953057690971698641315042356789103777724442⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1563_1200 : bothSeg evalE (oGrid.idx 1563) (oGrid.dm 1563) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1563) oGrid.kl oGrid.kr 400 1200 ⟨false,
  220885089135874055626779193979779953057690971698641315042356789103777724442⟩ ⟨false, 0⟩ ⟨false,
  348649167886796940988835866181594581272675066239032764261742774903844399814⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1563_1600 : bothSeg evalE (oGrid.idx 1563) (oGrid.dm 1563) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1563) oGrid.kl oGrid.kr 400 1600 ⟨false,
  348649167886796940988835866181594581272675066239032764261742774903844399814⟩ ⟨false, 0⟩ ⟨false,
  524907309173564477942454522951671085976403713531944947457105748108684136368⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1563_2000 : bothSeg evalE (oGrid.idx 1563) (oGrid.dm 1563) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1563) oGrid.kl oGrid.kr 400 2000 ⟨false,
  524907309173564477942454522951671085976403713531944947457105748108684136368⟩ ⟨false, 0⟩ ⟨false,
  748375010776065205838635649508472140658054857050681648806772437900214793902⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1563_2400 : bothLoop evalE (oGrid.idx 1563) (oGrid.dm 1563) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1563) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  748375010776065205838635649508472140658054857050681648806772437900214793902⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1563 : oGrid.row evalE 1563 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1563_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1563_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1563_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1563_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1563_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1563_2000).1
    (bothLoop_sound b_1563_2400).1))))))

theorem n_row_1563 : nGrid.row evalE 1563 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1563_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1563_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1563_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1563_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1563_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1563_2000).2 (bothLoop_sound b_1563_2400).2))))))

theorem b_1564_0 : bothSeg evalE (oGrid.idx 1564) (oGrid.dm 1564) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1564) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  76835182740964760766157019578018090699906467887909584210980455383407866538⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1564_400 : bothSeg evalE (oGrid.idx 1564) (oGrid.dm 1564) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1564) oGrid.kl oGrid.kr 400 400 ⟨false,
  76835182740964760766157019578018090699906467887909584210980455383407866538⟩ ⟨false, 0⟩ ⟨false,
  137929304109548493529323709301592657798491056243362852129332516153066988762⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1564_800 : bothSeg evalE (oGrid.idx 1564) (oGrid.dm 1564) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1564) oGrid.kl oGrid.kr 400 800 ⟨false,
  137929304109548493529323709301592657798491056243362852129332516153066988762⟩ ⟨false, 0⟩ ⟨false,
  220957817087638981238588944591792050561821816539767463158109132578174711278⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1564_1200 : bothSeg evalE (oGrid.idx 1564) (oGrid.dm 1564) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1564) oGrid.kl oGrid.kr 400 1200 ⟨false,
  220957817087638981238588944591792050561821816539767463158109132578174711278⟩ ⟨false, 0⟩ ⟨false,
  349027204870126961393549737455488640397868461385490909635151451991091068150⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1564_1600 : bothSeg evalE (oGrid.idx 1564) (oGrid.dm 1564) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1564) oGrid.kl oGrid.kr 400 1600 ⟨false,
  349027204870126961393549737455488640397868461385490909635151451991091068150⟩ ⟨false, 0⟩ ⟨false,
  525554229320444179322458932232695782314086817574695025252348980925919950010⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1564_2000 : bothSeg evalE (oGrid.idx 1564) (oGrid.dm 1564) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1564) oGrid.kl oGrid.kr 400 2000 ⟨false,
  525554229320444179322458932232695782314086817574695025252348980925919950010⟩ ⟨false, 0⟩ ⟨false,
  749261334282201984528401708329954285273026674908817788543119084527427771696⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1564_2400 : bothLoop evalE (oGrid.idx 1564) (oGrid.dm 1564) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1564) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  749261334282201984528401708329954285273026674908817788543119084527427771696⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1564 : oGrid.row evalE 1564 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1564_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1564_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1564_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1564_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1564_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1564_2000).1
    (bothLoop_sound b_1564_2400).1))))))

theorem n_row_1564 : nGrid.row evalE 1564 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1564_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1564_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1564_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1564_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1564_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1564_2000).2 (bothLoop_sound b_1564_2400).2))))))

theorem b_1565_0 : bothSeg evalE (oGrid.idx 1565) (oGrid.dm 1565) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1565) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  76650679836872189131875887014095630241027270725161901324533432979430668928⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1565_400 : bothSeg evalE (oGrid.idx 1565) (oGrid.dm 1565) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1565) oGrid.kl oGrid.kr 400 400 ⟨false,
  76650679836872189131875887014095630241027270725161901324533432979430668928⟩ ⟨false, 0⟩ ⟨false,
  137652016307440771848000773535359634244429402152024854935840539527789330806⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1565_800 : bothSeg evalE (oGrid.idx 1565) (oGrid.dm 1565) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1565) oGrid.kl oGrid.kr 400 800 ⟨false,
  137652016307440771848000773535359634244429402152024854935840539527789330806⟩ ⟨false, 0⟩ ⟨false,
  221024901673325608465788690280654620123232439068053972067616358357917218870⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1565_1200 : bothSeg evalE (oGrid.idx 1565) (oGrid.dm 1565) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1565) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221024901673325608465788690280654620123232439068053972067616358357917218870⟩ ⟨false, 0⟩ ⟨false,
  349399576459543025665331255329519272096043798829126410776768863445390528562⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1565_1600 : bothSeg evalE (oGrid.idx 1565) (oGrid.dm 1565) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1565) oGrid.kl oGrid.kr 400 1600 ⟨false,
  349399576459543025665331255329519272096043798829126410776768863445390528562⟩ ⟨false, 0⟩ ⟨false,
  526195493762057173851584340503198551800662196820078361796261425892740786696⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1565_2000 : bothSeg evalE (oGrid.idx 1565) (oGrid.dm 1565) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1565) oGrid.kl oGrid.kr 400 2000 ⟨false,
  526195493762057173851584340503198551800662196820078361796261425892740786696⟩ ⟨false, 0⟩ ⟨false,
  750142029911199129558467690080781949713537596791264134621544898633995790084⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1565_2400 : bothLoop evalE (oGrid.idx 1565) (oGrid.dm 1565) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1565) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  750142029911199129558467690080781949713537596791264134621544898633995790084⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1565 : oGrid.row evalE 1565 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1565_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1565_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1565_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1565_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1565_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1565_2000).1
    (bothLoop_sound b_1565_2400).1))))))

theorem n_row_1565 : nGrid.row evalE 1565 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1565_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1565_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1565_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1565_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1565_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1565_2000).2 (bothLoop_sound b_1565_2400).2))))))

theorem b_1566_0 : bothSeg evalE (oGrid.idx 1566) (oGrid.dm 1566) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1566) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  76452702273443097594981423690421700718142706490154736984055859263915893574⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1566_400 : bothSeg evalE (oGrid.idx 1566) (oGrid.dm 1566) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1566) oGrid.kl oGrid.kr 400 400 ⟨false,
  76452702273443097594981423690421700718142706490154736984055859263915893574⟩ ⟨false, 0⟩ ⟨false,
  137369431306644822511340876075948131415174699428669226099012696991165140016⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1566_800 : bothSeg evalE (oGrid.idx 1566) (oGrid.dm 1566) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1566) oGrid.kl oGrid.kr 400 800 ⟨false,
  137369431306644822511340876075948131415174699428669226099012696991165140016⟩ ⟨false, 0⟩ ⟨false,
  221086796101765627535961439417170700903649342386300651871920036715400229250⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1566_1200 : bothSeg evalE (oGrid.idx 1566) (oGrid.dm 1566) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1566) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221086796101765627535961439417170700903649342386300651871920036715400229250⟩ ⟨false, 0⟩ ⟨false,
  349766735838846927028230982028248376234670135840778698025156170487021787436⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1566_1600 : bothSeg evalE (oGrid.idx 1566) (oGrid.dm 1566) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1566) oGrid.kl oGrid.kr 400 1600 ⟨false,
  349766735838846927028230982028248376234670135840778698025156170487021787436⟩ ⟨false, 0⟩ ⟨false,
  526831555630907376272497988726775335125468386547050813112565069562119807122⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1566_2000 : bothSeg evalE (oGrid.idx 1566) (oGrid.dm 1566) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1566) oGrid.kl oGrid.kr 400 2000 ⟨false,
  526831555630907376272497988726775335125468386547050813112565069562119807122⟩ ⟨false, 0⟩ ⟨false,
  751017550740327443524051626995556992637794923523339063869439677923379162052⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1566_2400 : bothLoop evalE (oGrid.idx 1566) (oGrid.dm 1566) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1566) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  751017550740327443524051626995556992637794923523339063869439677923379162052⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1566 : oGrid.row evalE 1566 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1566_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1566_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1566_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1566_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1566_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1566_2000).1
    (bothLoop_sound b_1566_2400).1))))))

theorem n_row_1566 : nGrid.row evalE 1566 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1566_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1566_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1566_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1566_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1566_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1566_2000).2 (bothLoop_sound b_1566_2400).2))))))

theorem b_1567_0 : bothSeg evalE (oGrid.idx 1567) (oGrid.dm 1567) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1567) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  76241591258577168404131605087697169037546136130494998620419063621805609574⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1567_400 : bothSeg evalE (oGrid.idx 1567) (oGrid.dm 1567) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1567) oGrid.kl oGrid.kr 400 400 ⟨false,
  76241591258577168404131605087697169037546136130494998620419063621805609574⟩ ⟨false, 0⟩ ⟨false,
  137082044872519751357324233945673488398907238591412739778801083644016749678⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1567_800 : bothSeg evalE (oGrid.idx 1567) (oGrid.dm 1567) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1567) oGrid.kl oGrid.kr 400 800 ⟨false,
  137082044872519751357324233945673488398907238591412739778801083644016749678⟩ ⟨false, 0⟩ ⟨false,
  221143968169079613914823565147272363114217785732088906728235267908884435024⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1567_1200 : bothSeg evalE (oGrid.idx 1567) (oGrid.dm 1567) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1567) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221143968169079613914823565147272363114217785732088906728235267908884435024⟩ ⟨false, 0⟩ ⟨false,
  350129150779217620957878106523042634234289762898615894823740385188934351656⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1567_1600 : bothSeg evalE (oGrid.idx 1567) (oGrid.dm 1567) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1567) oGrid.kl oGrid.kr 400 1600 ⟨false,
  350129150779217620957878106523042634234289762898615894823740385188934351656⟩ ⟨false, 0⟩ ⟨false,
  527462882646973061609529473496950115696433085491108271214717920254415804044⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1567_2000 : bothSeg evalE (oGrid.idx 1567) (oGrid.dm 1567) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1567) oGrid.kl oGrid.kr 400 2000 ⟨false,
  527462882646973061609529473496950115696433085491108271214717920254415804044⟩ ⟨false, 0⟩ ⟨false,
  751888364434406222558525243040299007617983003717792691494569538232726595306⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1567_2400 : bothLoop evalE (oGrid.idx 1567) (oGrid.dm 1567) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1567) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  751888364434406222558525243040299007617983003717792691494569538232726595306⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1567 : oGrid.row evalE 1567 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1567_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1567_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1567_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1567_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1567_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1567_2000).1
    (bothLoop_sound b_1567_2400).1))))))

theorem n_row_1567 : nGrid.row evalE 1567 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1567_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1567_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1567_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1567_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1567_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1567_2000).2 (bothLoop_sound b_1567_2400).2))))))

theorem b_1568_0 : bothSeg evalE (oGrid.idx 1568) (oGrid.dm 1568) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1568) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  76017708198894808526673769674093123800162503503855915035113247747123926278⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1568_400 : bothSeg evalE (oGrid.idx 1568) (oGrid.dm 1568) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1568) oGrid.kl oGrid.kr 400 400 ⟨false,
  76017708198894808526673769674093123800162503503855915035113247747123926278⟩ ⟨false, 0⟩ ⟨false,
  136790370916765566118539256623340585200679341965849216533420575134636180832⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1568_800 : bothSeg evalE (oGrid.idx 1568) (oGrid.dm 1568) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1568) oGrid.kl oGrid.kr 400 800 ⟨false,
  136790370916765566118539256623340585200679341965849216533420575134636180832⟩ ⟨false, 0⟩ ⟨false,
  221196905398804464727354753037161267118177974842272191428316285493669852182⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1568_1200 : bothSeg evalE (oGrid.idx 1568) (oGrid.dm 1568) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1568) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221196905398804464727354753037161267118177974842272191428316285493669852182⟩ ⟨false, 0⟩ ⟨false,
  350487308779338453992718389132948130771680407510047236002232101515278889030⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1568_1600 : bothSeg evalE (oGrid.idx 1568) (oGrid.dm 1568) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1568) oGrid.kl oGrid.kr 400 1600 ⟨false,
  350487308779338453992718389132948130771680407510047236002232101515278889030⟩ ⟨false, 0⟩ ⟨false,
  528089962257833936475203860596102982998777967178120055418719306689647464416⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1568_2000 : bothSeg evalE (oGrid.idx 1568) (oGrid.dm 1568) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1568) oGrid.kl oGrid.kr 400 2000 ⟨false,
  528089962257833936475203860596102982998777967178120055418719306689647464416⟩ ⟨false, 0⟩ ⟨false,
  752754958385930249568892942639567329488602026994021208106330323258457511694⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1568_2400 : bothLoop evalE (oGrid.idx 1568) (oGrid.dm 1568) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1568) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  752754958385930249568892942639567329488602026994021208106330323258457511694⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1568 : oGrid.row evalE 1568 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1568_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1568_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1568_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1568_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1568_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1568_2000).1
    (bothLoop_sound b_1568_2400).1))))))

theorem n_row_1568 : nGrid.row evalE 1568 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1568_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1568_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1568_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1568_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1568_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1568_2000).2 (bothLoop_sound b_1568_2400).2))))))

theorem b_1569_0 : bothSeg evalE (oGrid.idx 1569) (oGrid.dm 1569) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1569) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  75781426008032741889308546265462024677421445051747124579730566408121489822⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1569_400 : bothSeg evalE (oGrid.idx 1569) (oGrid.dm 1569) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1569) oGrid.kl oGrid.kr 400 400 ⟨false,
  75781426008032741889308546265462024677421445051747124579730566408121489822⟩ ⟨false, 0⟩ ⟨false,
  136494916811715479729429027380312318315398099251280867888939417702534290250⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1569_800 : bothSeg evalE (oGrid.idx 1569) (oGrid.dm 1569) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1569) oGrid.kl oGrid.kr 400 800 ⟨false,
  136494916811715479729429027380312318315398099251280867888939417702534290250⟩ ⟨false, 0⟩ ⟨false,
  221246090816076681682169582949766329314220839118809955598430467269878253428⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1569_1200 : bothSeg evalE (oGrid.idx 1569) (oGrid.dm 1569) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1569) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221246090816076681682169582949766329314220839118809955598430467269878253428⟩ ⟨false, 0⟩ ⟨false,
  350841692839580239500301618673778557173985644432265553453553237764389907242⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1569_1600 : bothSeg evalE (oGrid.idx 1569) (oGrid.dm 1569) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1569) oGrid.kl oGrid.kr 400 1600 ⟨false,
  350841692839580239500301618673778557173985644432265553453553237764389907242⟩ ⟨false, 0⟩ ⟨false,
  528713277412854057549277053316512928469033455631602148240499147508513573336⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1569_2000 : bothSeg evalE (oGrid.idx 1569) (oGrid.dm 1569) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1569) oGrid.kl oGrid.kr 400 2000 ⟨false,
  528713277412854057549277053316512928469033455631602148240499147508513573336⟩ ⟨false, 0⟩ ⟨false,
  753617815489252634672105663871663932119775900858785404839522105261643833554⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1569_2400 : bothLoop evalE (oGrid.idx 1569) (oGrid.dm 1569) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1569) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  753617815489252634672105663871663932119775900858785404839522105261643833554⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1569 : oGrid.row evalE 1569 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1569_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1569_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1569_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1569_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1569_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1569_2000).1
    (bothLoop_sound b_1569_2400).1))))))

theorem n_row_1569 : nGrid.row evalE 1569 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1569_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1569_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1569_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1569_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1569_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1569_2000).2 (bothLoop_sound b_1569_2400).2))))))

theorem b_1570_0 : bothSeg evalE (oGrid.idx 1570) (oGrid.dm 1570) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1570) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  75533146996504164390050688711502253283269683762209292794825489775280500278⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1570_400 : bothSeg evalE (oGrid.idx 1570) (oGrid.dm 1570) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1570) oGrid.kl oGrid.kr 400 400 ⟨false,
  75533146996504164390050688711502253283269683762209292794825489775280500278⟩ ⟨false, 0⟩ ⟨false,
  136196213297148299802564174460281235164033037930380898313791610514914485738⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1570_800 : bothSeg evalE (oGrid.idx 1570) (oGrid.dm 1570) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1570) oGrid.kl oGrid.kr 400 800 ⟨false,
  136196213297148299802564174460281235164033037930380898313791610514914485738⟩ ⟨false, 0⟩ ⟨false,
  221292032502211360763521448843119316959829710995621314806922617380048431000⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1570_1200 : bothSeg evalE (oGrid.idx 1570) (oGrid.dm 1570) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1570) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221292032502211360763521448843119316959829710995621314806922617380048431000⟩ ⟨false, 0⟩ ⟨false,
  351192811016580040662077587720042619319362682452938652046132171532864770480⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1570_1600 : bothSeg evalE (oGrid.idx 1570) (oGrid.dm 1570) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1570) oGrid.kl oGrid.kr 400 1600 ⟨false,
  351192811016580040662077587720042619319362682452938652046132171532864770480⟩ ⟨false, 0⟩ ⟨false,
  529333336117760457493566835051460653015070607310510053928140966598582398648⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1570_2000 : bothSeg evalE (oGrid.idx 1570) (oGrid.dm 1570) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1570) oGrid.kl oGrid.kr 400 2000 ⟨false,
  529333336117760457493566835051460653015070607310510053928140966598582398648⟩ ⟨false, 0⟩ ⟨false,
  754477443695163363095689822221948036324396678440422756177713520404645097222⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1570_2400 : bothLoop evalE (oGrid.idx 1570) (oGrid.dm 1570) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1570) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  754477443695163363095689822221948036324396678440422756177713520404645097222⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1570 : oGrid.row evalE 1570 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1570_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1570_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1570_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1570_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1570_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1570_2000).1
    (bothLoop_sound b_1570_2400).1))))))

theorem n_row_1570 : nGrid.row evalE 1570 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1570_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1570_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1570_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1570_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1570_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1570_2000).2 (bothLoop_sound b_1570_2400).2))))))

theorem b_1571_0 : bothSeg evalE (oGrid.idx 1571) (oGrid.dm 1571) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1571) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  75273292232499348903938791233881004762681775278828634398704147846665451266⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1571_400 : bothSeg evalE (oGrid.idx 1571) (oGrid.dm 1571) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1571) oGrid.kl oGrid.kr 400 400 ⟨false,
  75273292232499348903938791233881004762681775278828634398704147846665451266⟩ ⟨false, 0⟩ ⟨false,
  135894792505843311728157460895775071700959478421393557650765234128990135098⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1571_800 : bothSeg evalE (oGrid.idx 1571) (oGrid.dm 1571) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1571) oGrid.kl oGrid.kr 400 800 ⟨false,
  135894792505843311728157460895775071700959478421393557650765234128990135098⟩ ⟨false, 0⟩ ⟨false,
  221335242830366346452216959956301873157125254720650668632658916703698970660⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1571_1200 : bothSeg evalE (oGrid.idx 1571) (oGrid.dm 1571) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1571) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221335242830366346452216959956301873157125254720650668632658916703698970660⟩ ⟨false, 0⟩ ⟨false,
  351541175658905118437048716510219064468893693890593175644038679988223221210⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1571_1600 : bothSeg evalE (oGrid.idx 1571) (oGrid.dm 1571) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1571) oGrid.kl oGrid.kr 400 1600 ⟨false,
  351541175658905118437048716510219064468893693890593175644038679988223221210⟩ ⟨false, 0⟩ ⟨false,
  529950650670306936062761656178224827707167423794519145582714290185974433198⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1571_2000 : bothSeg evalE (oGrid.idx 1571) (oGrid.dm 1571) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1571) oGrid.kl oGrid.kr 400 2000 ⟨false,
  529950650670306936062761656178224827707167423794519145582714290185974433198⟩ ⟨false, 0⟩ ⟨false,
  755334355246553008303059391209468517405583869481394921643750982548727970956⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1571_2400 : bothLoop evalE (oGrid.idx 1571) (oGrid.dm 1571) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1571) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  755334355246553008303059391209468517405583869481394921643750982548727970956⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1571 : oGrid.row evalE 1571 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1571_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1571_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1571_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1571_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1571_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1571_2000).1
    (bothLoop_sound b_1571_2400).1))))))

theorem n_row_1571 : nGrid.row evalE 1571 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1571_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1571_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1571_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1571_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1571_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1571_2000).2 (bothLoop_sound b_1571_2400).2))))))

end SandierSerfaty.CertData.Box
