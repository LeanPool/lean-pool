/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1536–1547

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1536_0 : bothSeg evalE (oGrid.idx 1536) (oGrid.dm 1536) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1536) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  75890242406523093476435905903360495030017369000371928624340041477810462474⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1536_400 : bothSeg evalE (oGrid.idx 1536) (oGrid.dm 1536) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1536) oGrid.kl oGrid.kr 400 400 ⟨false,
  75890242406523093476435905903360495030017369000371928624340041477810462474⟩ ⟨false, 0⟩ ⟨false,
  141972497265555537045430795740382253749627026567730660874968703277866419198⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1536_800 : bothSeg evalE (oGrid.idx 1536) (oGrid.dm 1536) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1536) oGrid.kl oGrid.kr 400 800 ⟨false,
  141972497265555537045430795740382253749627026567730660874968703277866419198⟩ ⟨false, 0⟩ ⟨false,
  215562378889862247876253566924026034013885127860551347942599794992840360830⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1536_1200 : bothSeg evalE (oGrid.idx 1536) (oGrid.dm 1536) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1536) oGrid.kl oGrid.kr 400 1200 ⟨false,
  215562378889862247876253566924026034013885127860551347942599794992840360830⟩ ⟨false, 0⟩ ⟨false,
  335074881180812789362196233730785738401013294318037488609380809286882836812⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1536_1600 : bothSeg evalE (oGrid.idx 1536) (oGrid.dm 1536) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1536) oGrid.kl oGrid.kr 400 1600 ⟨false,
  335074881180812789362196233730785738401013294318037488609380809286882836812⟩ ⟨false, 0⟩ ⟨false,
  504077029493518688389571992265602302516740362436821106784033488968579895940⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1536_2000 : bothSeg evalE (oGrid.idx 1536) (oGrid.dm 1536) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1536) oGrid.kl oGrid.kr 400 2000 ⟨false,
  504077029493518688389571992265602302516740362436821106784033488968579895940⟩ ⟨false, 0⟩ ⟨false,
  721091563294815668486278044865205405097040630547448331198746742141270357430⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1536_2400 : bothLoop evalE (oGrid.idx 1536) (oGrid.dm 1536) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1536) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  721091563294815668486278044865205405097040630547448331198746742141270357430⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1536 : oGrid.row evalE 1536 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1536_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1536_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1536_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1536_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1536_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1536_2000).1
    (bothLoop_sound b_1536_2400).1))))))

theorem n_row_1536 : nGrid.row evalE 1536 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1536_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1536_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1536_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1536_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1536_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1536_2000).2 (bothLoop_sound b_1536_2400).2))))))

theorem b_1537_0 : bothSeg evalE (oGrid.idx 1537) (oGrid.dm 1537) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1537) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  76126878427194019030881096885396851007633033248414328770696061633100747642⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1537_400 : bothSeg evalE (oGrid.idx 1537) (oGrid.dm 1537) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1537) oGrid.kl oGrid.kr 400 400 ⟨false,
  76126878427194019030881096885396851007633033248414328770696061633100747642⟩ ⟨false, 0⟩ ⟨false,
  141986964602162281103164278051354274318416695149740516731207862655373922038⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1537_800 : bothSeg evalE (oGrid.idx 1537) (oGrid.dm 1537) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1537) oGrid.kl oGrid.kr 400 800 ⟨false,
  141986964602162281103164278051354274318416695149740516731207862655373922038⟩ ⟨false, 0⟩ ⟨false,
  215900630987000866820662199472283912202222857329181635182577902220671879114⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1537_1200 : bothSeg evalE (oGrid.idx 1537) (oGrid.dm 1537) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1537) oGrid.kl oGrid.kr 400 1200 ⟨false,
  215900630987000866820662199472283912202222857329181635182577902220671879114⟩ ⟨false, 0⟩ ⟨false,
  335719027271446820093158589105707490155220567259555012259037613891750356756⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1537_1600 : bothSeg evalE (oGrid.idx 1537) (oGrid.dm 1537) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1537) oGrid.kl oGrid.kr 400 1600 ⟨false,
  335719027271446820093158589105707490155220567259555012259037613891750356756⟩ ⟨false, 0⟩ ⟨false,
  504989777404113489579722715075637844883060092262109913258098564971944780662⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1537_2000 : bothSeg evalE (oGrid.idx 1537) (oGrid.dm 1537) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1537) oGrid.kl oGrid.kr 400 2000 ⟨false,
  504989777404113489579722715075637844883060092262109913258098564971944780662⟩ ⟨false, 0⟩ ⟨false,
  722242942054093081481276606477906057149354825289338345318071234870834441222⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1537_2400 : bothLoop evalE (oGrid.idx 1537) (oGrid.dm 1537) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1537) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  722242942054093081481276606477906057149354825289338345318071234870834441222⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1537 : oGrid.row evalE 1537 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1537_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1537_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1537_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1537_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1537_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1537_2000).1
    (bothLoop_sound b_1537_2400).1))))))

theorem n_row_1537 : nGrid.row evalE 1537 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1537_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1537_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1537_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1537_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1537_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1537_2000).2 (bothLoop_sound b_1537_2400).2))))))

theorem b_1538_0 : bothSeg evalE (oGrid.idx 1538) (oGrid.dm 1538) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1538) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  76349694460839518417890198676789040779318619997013787364524942453296457344⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1538_400 : bothSeg evalE (oGrid.idx 1538) (oGrid.dm 1538) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1538) oGrid.kl oGrid.kr 400 400 ⟨false,
  76349694460839518417890198676789040779318619997013787364524942453296457344⟩ ⟨false, 0⟩ ⟨false,
  141988113836479115781411574838682022086670499135544085327706187613496710114⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1538_800 : bothSeg evalE (oGrid.idx 1538) (oGrid.dm 1538) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1538) oGrid.kl oGrid.kr 400 800 ⟨false,
  141988113836479115781411574838682022086670499135544085327706187613496710114⟩ ⟨false, 0⟩ ⟨false,
  216227119575809158059049531048775659949862305409689965311852053742013788018⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1538_1200 : bothSeg evalE (oGrid.idx 1538) (oGrid.dm 1538) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1538) oGrid.kl oGrid.kr 400 1200 ⟨false,
  216227119575809158059049531048775659949862305409689965311852053742013788018⟩ ⟨false, 0⟩ ⟨false,
  336351388535861943728001713834049695936971064203052987342564508960553680840⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1538_1600 : bothSeg evalE (oGrid.idx 1538) (oGrid.dm 1538) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1538) oGrid.kl oGrid.kr 400 1600 ⟨false,
  336351388535861943728001713834049695936971064203052987342564508960553680840⟩ ⟨false, 0⟩ ⟨false,
  505890751599501716498801145992814287611217110348886023279995348553718117750⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1538_2000 : bothSeg evalE (oGrid.idx 1538) (oGrid.dm 1538) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1538) oGrid.kl oGrid.kr 400 2000 ⟨false,
  505890751599501716498801145992814287611217110348886023279995348553718117750⟩ ⟨false, 0⟩ ⟨false,
  723382576445893407915220037899578991182763195313863824162402596004728926214⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1538_2400 : bothLoop evalE (oGrid.idx 1538) (oGrid.dm 1538) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1538) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  723382576445893407915220037899578991182763195313863824162402596004728926214⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1538 : oGrid.row evalE 1538 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1538_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1538_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1538_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1538_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1538_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1538_2000).1
    (bothLoop_sound b_1538_2400).1))))))

theorem n_row_1538 : nGrid.row evalE 1538 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1538_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1538_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1538_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1538_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1538_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1538_2000).2 (bothLoop_sound b_1538_2400).2))))))

theorem b_1539_0 : bothSeg evalE (oGrid.idx 1539) (oGrid.dm 1539) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1539) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  76558449740280246079961049609050365457242363953799657928883715734389968882⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1539_400 : bothSeg evalE (oGrid.idx 1539) (oGrid.dm 1539) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1539) oGrid.kl oGrid.kr 400 400 ⟨false,
  76558449740280246079961049609050365457242363953799657928883715734389968882⟩ ⟨false, 0⟩ ⟨false,
  141976036148012193925149485336288925749969872593345316326685295982387151286⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1539_800 : bothSeg evalE (oGrid.idx 1539) (oGrid.dm 1539) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1539) oGrid.kl oGrid.kr 400 800 ⟨false,
  141976036148012193925149485336288925749969872593345316326685295982387151286⟩ ⟨false, 0⟩ ⟨false,
  216541856045436722297587600181424002765509771648820472037725116263933792048⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1539_1200 : bothSeg evalE (oGrid.idx 1539) (oGrid.dm 1539) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1539) oGrid.kl oGrid.kr 400 1200 ⟨false,
  216541856045436722297587600181424002765509771648820472037725116263933792048⟩ ⟨false, 0⟩ ⟨false,
  336971976335714231340094489563910989906663348384280595501567998124526546628⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1539_1600 : bothSeg evalE (oGrid.idx 1539) (oGrid.dm 1539) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1539) oGrid.kl oGrid.kr 400 1600 ⟨false,
  336971976335714231340094489563910989906663348384280595501567998124526546628⟩ ⟨false, 0⟩ ⟨false,
  506779963387356879121661473210857500606005806338227254943913671877824669758⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1539_2000 : bothSeg evalE (oGrid.idx 1539) (oGrid.dm 1539) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1539) oGrid.kl oGrid.kr 400 2000 ⟨false,
  506779963387356879121661473210857500606005806338227254943913671877824669758⟩ ⟨false, 0⟩ ⟨false,
  724510477720625838567078123983984799629020832787423122291476620796457138296⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1539_2400 : bothLoop evalE (oGrid.idx 1539) (oGrid.dm 1539) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1539) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  724510477720625838567078123983984799629020832787423122291476620796457138296⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1539 : oGrid.row evalE 1539 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1539_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1539_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1539_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1539_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1539_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1539_2000).1
    (bothLoop_sound b_1539_2400).1))))))

theorem n_row_1539 : nGrid.row evalE 1539 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1539_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1539_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1539_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1539_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1539_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1539_2000).2 (bothLoop_sound b_1539_2400).2))))))

theorem b_1540_0 : bothSeg evalE (oGrid.idx 1540) (oGrid.dm 1540) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1540) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  76752892890014269552660514667245314634506051956705901411312399731119748392⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1540_400 : bothSeg evalE (oGrid.idx 1540) (oGrid.dm 1540) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1540) oGrid.kl oGrid.kr 400 400 ⟨false,
  76752892890014269552660514667245314634506051956705901411312399731119748392⟩ ⟨false, 0⟩ ⟨false,
  141950831379909708805040753598999396505608263236237462180236304364990789270⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1540_800 : bothSeg evalE (oGrid.idx 1540) (oGrid.dm 1540) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1540) oGrid.kl oGrid.kr 400 800 ⟨false,
  141950831379909708805040753598999396505608263236237462180236304364990789270⟩ ⟨false, 0⟩ ⟨false,
  216844862610676571008014247277720638206024161112578956905068904861380366426⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1540_1200 : bothSeg evalE (oGrid.idx 1540) (oGrid.dm 1540) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1540) oGrid.kl oGrid.kr 400 1200 ⟨false,
  216844862610676571008014247277720638206024161112578956905068904861380366426⟩ ⟨false, 0⟩ ⟨false,
  337580812858397221483179226228136121123881244029887069658959827964014536304⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1540_1600 : bothSeg evalE (oGrid.idx 1540) (oGrid.dm 1540) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1540) oGrid.kl oGrid.kr 400 1600 ⟨false,
  337580812858397221483179226228136121123881244029887069658959827964014536304⟩ ⟨false, 0⟩ ⟨false,
  507657434901191488349239611822679211966727705673295369221875219581199793572⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1540_2000 : bothSeg evalE (oGrid.idx 1540) (oGrid.dm 1540) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1540) oGrid.kl oGrid.kr 400 2000 ⟨false,
  507657434901191488349239611822679211966727705673295369221875219581199793572⟩ ⟨false, 0⟩ ⟨false,
  725626667954614816320835192039929500416349248873872873158218782130902534212⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1540_2400 : bothLoop evalE (oGrid.idx 1540) (oGrid.dm 1540) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1540) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  725626667954614816320835192039929500416349248873872873158218782130902534212⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1540 : oGrid.row evalE 1540 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1540_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1540_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1540_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1540_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1540_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1540_2000).1
    (bothLoop_sound b_1540_2400).1))))))

theorem n_row_1540 : nGrid.row evalE 1540 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1540_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1540_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1540_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1540_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1540_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1540_2000).2 (bothLoop_sound b_1540_2400).2))))))

theorem b_1541_0 : bothSeg evalE (oGrid.idx 1541) (oGrid.dm 1541) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1541) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  76932821111559835904969548701638889968423806114362107291616512436326348424⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1541_400 : bothSeg evalE (oGrid.idx 1541) (oGrid.dm 1541) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1541) oGrid.kl oGrid.kr 400 400 ⟨false,
  76932821111559835904969548701638889968423806114362107291616512436326348424⟩ ⟨false, 0⟩ ⟨false,
  141912629814210692133669107736887235404240186246893183290700873127151933408⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1541_800 : bothSeg evalE (oGrid.idx 1541) (oGrid.dm 1541) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1541) oGrid.kl oGrid.kr 400 800 ⟨false,
  141912629814210692133669107736887235404240186246893183290700873127151933408⟩ ⟨false, 0⟩ ⟨false,
  217136194200764208957349367038808855723229712646909268543135756886716219168⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1541_1200 : bothSeg evalE (oGrid.idx 1541) (oGrid.dm 1541) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1541) oGrid.kl oGrid.kr 400 1200 ⟨false,
  217136194200764208957349367038808855723229712646909268543135756886716219168⟩ ⟨false, 0⟩ ⟨false,
  338177953005840782553996566674110984477433682296678435791038234894888107940⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1541_1600 : bothSeg evalE (oGrid.idx 1541) (oGrid.dm 1541) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1541) oGrid.kl oGrid.kr 400 1600 ⟨false,
  338177953005840782553996566674110984477433682296678435791038234894888107940⟩ ⟨false, 0⟩ ⟨false,
  508523220989155754934487102220791072914388026259990553322097390330436123132⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1541_2000 : bothSeg evalE (oGrid.idx 1541) (oGrid.dm 1541) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1541) oGrid.kl oGrid.kr 400 2000 ⟨false,
  508523220989155754934487102220791072914388026259990553322097390330436123132⟩ ⟨false, 0⟩ ⟨false,
  726731201938898656329100979324406808013318483346054360860527490992811863354⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1541_2400 : bothLoop evalE (oGrid.idx 1541) (oGrid.dm 1541) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1541) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  726731201938898656329100979324406808013318483346054360860527490992811863354⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1541 : oGrid.row evalE 1541 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1541_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1541_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1541_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1541_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1541_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1541_2000).1
    (bothLoop_sound b_1541_2400).1))))))

theorem n_row_1541 : nGrid.row evalE 1541 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1541_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1541_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1541_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1541_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1541_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1541_2000).2 (bothLoop_sound b_1541_2400).2))))))

theorem b_1542_0 : bothSeg evalE (oGrid.idx 1542) (oGrid.dm 1542) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1542) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77098022673047297548488468329103403534614310074633066321273845421096784724⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1542_400 : bothSeg evalE (oGrid.idx 1542) (oGrid.dm 1542) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1542) oGrid.kl oGrid.kr 400 400 ⟨false,
  77098022673047297548488468329103403534614310074633066321273845421096784724⟩ ⟨false, 0⟩ ⟨false,
  141861556013295413101793764005767034425753070943278526526978834120878397240⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1542_800 : bothSeg evalE (oGrid.idx 1542) (oGrid.dm 1542) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1542) oGrid.kl oGrid.kr 400 800 ⟨false,
  141861556013295413101793764005767034425753070943278526526978834120878397240⟩ ⟨false, 0⟩ ⟨false,
  217415902739141004453200300484667502875717582583587506876856242909698663320⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1542_1200 : bothSeg evalE (oGrid.idx 1542) (oGrid.dm 1542) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1542) oGrid.kl oGrid.kr 400 1200 ⟨false,
  217415902739141004453200300484667502875717582583587506876856242909698663320⟩ ⟨false, 0⟩ ⟨false,
  338763448674274263348106503141236924163043104953642606015416155023495052990⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1542_1600 : bothSeg evalE (oGrid.idx 1542) (oGrid.dm 1542) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1542) oGrid.kl oGrid.kr 400 1600 ⟨false,
  338763448674274263348106503141236924163043104953642606015416155023495052990⟩ ⟨false, 0⟩ ⟨false,
  509377373493800576823232508772339549169359924575955709549891269731347399570⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1542_2000 : bothSeg evalE (oGrid.idx 1542) (oGrid.dm 1542) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1542) oGrid.kl oGrid.kr 400 2000 ⟨false,
  509377373493800576823232508772339549169359924575955709549891269731347399570⟩ ⟨false, 0⟩ ⟨false,
  727824131458992454614615322986150758726797381045442228645520915921410839892⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1542_2400 : bothLoop evalE (oGrid.idx 1542) (oGrid.dm 1542) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1542) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  727824131458992454614615322986150758726797381045442228645520915921410839892⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1542 : oGrid.row evalE 1542 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1542_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1542_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1542_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1542_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1542_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1542_2000).1
    (bothLoop_sound b_1542_2400).1))))))

theorem n_row_1542 : nGrid.row evalE 1542 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1542_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1542_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1542_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1542_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1542_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1542_2000).2 (bothLoop_sound b_1542_2400).2))))))

theorem b_1543_0 : bothSeg evalE (oGrid.idx 1543) (oGrid.dm 1543) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1543) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77248301414100175742401705663392064863064446282568057060090327429026950758⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1543_400 : bothSeg evalE (oGrid.idx 1543) (oGrid.dm 1543) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1543) oGrid.kl oGrid.kr 400 400 ⟨false,
  77248301414100175742401705663392064863064446282568057060090327429026950758⟩ ⟨false, 0⟩ ⟨false,
  141797736120536328228642481887794978820940105054851998283924319282280964840⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1543_800 : bothSeg evalE (oGrid.idx 1543) (oGrid.dm 1543) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1543) oGrid.kl oGrid.kr 400 800 ⟨false,
  141797736120536328228642481887794978820940105054851998283924319282280964840⟩ ⟨false, 0⟩ ⟨false,
  217684043746748334176001335606368788123677970510842104901683925127580657916⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1543_1200 : bothSeg evalE (oGrid.idx 1543) (oGrid.dm 1543) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1543) oGrid.kl oGrid.kr 400 1200 ⟨false,
  217684043746748334176001335606368788123677970510842104901683925127580657916⟩ ⟨false, 0⟩ ⟨false,
  339337355357520418679272636012172144684571183793459778569199271317582179154⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1543_1600 : bothSeg evalE (oGrid.idx 1543) (oGrid.dm 1543) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1543) oGrid.kl oGrid.kr 400 1600 ⟨false,
  339337355357520418679272636012172144684571183793459778569199271317582179154⟩ ⟨false, 0⟩ ⟨false,
  510219947855371301780186012879632479372617042771785778798316382516512967316⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1543_2000 : bothSeg evalE (oGrid.idx 1543) (oGrid.dm 1543) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1543) oGrid.kl oGrid.kr 400 2000 ⟨false,
  510219947855371301780186012879632479372617042771785778798316382516512967316⟩ ⟨false, 0⟩ ⟨false,
  728905511898181771980072490607947779180437125235541882584487391892965424618⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1543_2400 : bothLoop evalE (oGrid.idx 1543) (oGrid.dm 1543) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1543) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  728905511898181771980072490607947779180437125235541882584487391892965424618⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1543 : oGrid.row evalE 1543 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1543_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1543_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1543_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1543_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1543_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1543_2000).1
    (bothLoop_sound b_1543_2400).1))))))

theorem n_row_1543 : nGrid.row evalE 1543 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1543_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1543_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1543_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1543_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1543_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1543_2000).2 (bothLoop_sound b_1543_2400).2))))))

theorem b_1544_0 : bothSeg evalE (oGrid.idx 1544) (oGrid.dm 1544) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1544) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77383496317466042032541858562844983706378413020443477327384478905758323388⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1544_400 : bothSeg evalE (oGrid.idx 1544) (oGrid.dm 1544) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1544) oGrid.kl oGrid.kr 400 400 ⟨false,
  77383496317466042032541858562844983706378413020443477327384478905758323388⟩ ⟨false, 0⟩ ⟨false,
  141721350219725623851872585149549902884136691969924114961551285918333513076⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1544_800 : bothSeg evalE (oGrid.idx 1544) (oGrid.dm 1544) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1544) oGrid.kl oGrid.kr 400 800 ⟨false,
  141721350219725623851872585149549902884136691969924114961551285918333513076⟩ ⟨false, 0⟩ ⟨false,
  217940729171961939636574289996551944449614280078943891529376084785133622586⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1544_1200 : bothSeg evalE (oGrid.idx 1544) (oGrid.dm 1544) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1544) oGrid.kl oGrid.kr 400 1200 ⟨false,
  217940729171961939636574289996551944449614280078943891529376084785133622586⟩ ⟨false, 0⟩ ⟨false,
  339899784976929547099820539728679978020601601848011044294296119256436749178⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1544_1600 : bothSeg evalE (oGrid.idx 1544) (oGrid.dm 1544) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1544) oGrid.kl oGrid.kr 400 1600 ⟨false,
  339899784976929547099820539728679978020601601848011044294296119256436749178⟩ ⟨false, 0⟩ ⟨false,
  511051055941741702337346057164280986643570436474504891516049131566202757556⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1544_2000 : bothSeg evalE (oGrid.idx 1544) (oGrid.dm 1544) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1544) oGrid.kl oGrid.kr 400 2000 ⟨false,
  511051055941741702337346057164280986643570436474504891516049131566202757556⟩ ⟨false, 0⟩ ⟨false,
  729975455067456530263733237040398860863064349265037428909065488395061693264⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1544_2400 : bothLoop evalE (oGrid.idx 1544) (oGrid.dm 1544) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1544) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  729975455067456530263733237040398860863064349265037428909065488395061693264⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1544 : oGrid.row evalE 1544 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1544_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1544_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1544_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1544_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1544_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1544_2000).1
    (bothLoop_sound b_1544_2400).1))))))

theorem n_row_1544 : nGrid.row evalE 1544 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1544_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1544_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1544_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1544_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1544_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1544_2000).2 (bothLoop_sound b_1544_2400).2))))))

theorem b_1545_0 : bothSeg evalE (oGrid.idx 1545) (oGrid.dm 1545) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1545) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77503448864122163431652450335666877556364240430760542035187053067081539384⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1545_400 : bothSeg evalE (oGrid.idx 1545) (oGrid.dm 1545) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1545) oGrid.kl oGrid.kr 400 400 ⟨false,
  77503448864122163431652450335666877556364240430760542035187053067081539384⟩ ⟨false, 0⟩ ⟨false,
  141632559594541874220305745261676447793925549293406711376291721869304064344⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1545_800 : bothSeg evalE (oGrid.idx 1545) (oGrid.dm 1545) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1545) oGrid.kl oGrid.kr 400 800 ⟨false,
  141632559594541874220305745261676447793925549293406711376291721869304064344⟩ ⟨false, 0⟩ ⟨false,
  218186055157629767060989580428916376126114820354577591980908056325925941044⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1545_1200 : bothSeg evalE (oGrid.idx 1545) (oGrid.dm 1545) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1545) oGrid.kl oGrid.kr 400 1200 ⟨false,
  218186055157629767060989580428916376126114820354577591980908056325925941044⟩ ⟨false, 0⟩ ⟨false,
  340450833648417112522975260939953174569142088015046834160879680227938772806⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1545_1600 : bothSeg evalE (oGrid.idx 1545) (oGrid.dm 1545) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1545) oGrid.kl oGrid.kr 400 1600 ⟨false,
  340450833648417112522975260939953174569142088015046834160879680227938772806⟩ ⟨false, 0⟩ ⟨false,
  511870793815451434865660489651375498350229117044980617288599098415995547048⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1545_2000 : bothSeg evalE (oGrid.idx 1545) (oGrid.dm 1545) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1545) oGrid.kl oGrid.kr 400 2000 ⟨false,
  511870793815451434865660489651375498350229117044980617288599098415995547048⟩ ⟨false, 0⟩ ⟨false,
  731034056972548392741885372734223770317187616841237478071773095101373989472⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1545_2400 : bothLoop evalE (oGrid.idx 1545) (oGrid.dm 1545) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1545) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  731034056972548392741885372734223770317187616841237478071773095101373989472⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1545 : oGrid.row evalE 1545 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1545_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1545_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1545_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1545_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1545_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1545_2000).1
    (bothLoop_sound b_1545_2400).1))))))

theorem n_row_1545 : nGrid.row evalE 1545 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1545_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1545_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1545_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1545_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1545_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1545_2000).2 (bothLoop_sound b_1545_2400).2))))))

theorem b_1546_0 : bothSeg evalE (oGrid.idx 1546) (oGrid.dm 1546) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1546) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77608031875366615696396396257130984643675774782592720423584255089884559126⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1546_400 : bothSeg evalE (oGrid.idx 1546) (oGrid.dm 1546) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1546) oGrid.kl oGrid.kr 400 400 ⟨false,
  77608031875366615696396396257130984643675774782592720423584255089884559126⟩ ⟨false, 0⟩ ⟨false,
  141531565896812630048215268107670140963372495380215806518482312453309184352⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1546_800 : bothSeg evalE (oGrid.idx 1546) (oGrid.dm 1546) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1546) oGrid.kl oGrid.kr 400 800 ⟨false,
  141531565896812630048215268107670140963372495380215806518482312453309184352⟩ ⟨false, 0⟩ ⟨false,
  218420159806729020045685496927185432151638135161800510942565999129276314288⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1546_1200 : bothSeg evalE (oGrid.idx 1546) (oGrid.dm 1546) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1546) oGrid.kl oGrid.kr 400 1200 ⟨false,
  218420159806729020045685496927185432151638135161800510942565999129276314288⟩ ⟨false, 0⟩ ⟨false,
  340990639448120579089163013498437266838889444456458901795530872254362363992⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1546_1600 : bothSeg evalE (oGrid.idx 1546) (oGrid.dm 1546) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1546) oGrid.kl oGrid.kr 400 1600 ⟨false,
  340990639448120579089163013498437266838889444456458901795530872254362363992⟩ ⟨false, 0⟩ ⟨false,
  512679299499362712111774132122144741314834055939475772429385044342109481024⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1546_2000 : bothSeg evalE (oGrid.idx 1546) (oGrid.dm 1546) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1546) oGrid.kl oGrid.kr 400 2000 ⟨false,
  512679299499362712111774132122144741314834055939475772429385044342109481024⟩ ⟨false, 0⟩ ⟨false,
  732081455579587358020192213900792454967783594916756810250546413979919223796⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1546_2400 : bothLoop evalE (oGrid.idx 1546) (oGrid.dm 1546) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1546) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  732081455579587358020192213900792454967783594916756810250546413979919223796⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1546 : oGrid.row evalE 1546 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1546_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1546_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1546_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1546_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1546_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1546_2000).1
    (bothLoop_sound b_1546_2400).1))))))

theorem n_row_1546 : nGrid.row evalE 1546 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1546_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1546_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1546_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1546_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1546_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1546_2000).2 (bothLoop_sound b_1546_2400).2))))))

theorem b_1547_0 : bothSeg evalE (oGrid.idx 1547) (oGrid.dm 1547) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1547) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77697134555084407901573784053915492850311855093172872738155320873596301118⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1547_400 : bothSeg evalE (oGrid.idx 1547) (oGrid.dm 1547) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1547) oGrid.kl oGrid.kr 400 400 ⟨false,
  77697134555084407901573784053915492850311855093172872738155320873596301118⟩ ⟨false, 0⟩ ⟨false,
  141418566896188985869001572734089143682751183575786880672993760956827338060⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1547_800 : bothSeg evalE (oGrid.idx 1547) (oGrid.dm 1547) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1547) oGrid.kl oGrid.kr 400 800 ⟨false,
  141418566896188985869001572734089143682751183575786880672993760956827338060⟩ ⟨false, 0⟩ ⟨false,
  218643180401890738944952679273295407548004188044444452722060114264872193700⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1547_1200 : bothSeg evalE (oGrid.idx 1547) (oGrid.dm 1547) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1547) oGrid.kl oGrid.kr 400 1200 ⟨false,
  218643180401890738944952679273295407548004188044444452722060114264872193700⟩ ⟨false, 0⟩ ⟨false,
  341519339631923773237413140717546440711866487044767303363668596287662279516⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1547_1600 : bothSeg evalE (oGrid.idx 1547) (oGrid.dm 1547) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1547) oGrid.kl oGrid.kr 400 1600 ⟨false,
  341519339631923773237413140717546440711866487044767303363668596287662279516⟩ ⟨false, 0⟩ ⟨false,
  513476710196184503160845142116297446832510348366242364052856036227081632720⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1547_2000 : bothSeg evalE (oGrid.idx 1547) (oGrid.dm 1547) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1547) oGrid.kl oGrid.kr 400 2000 ⟨false,
  513476710196184503160845142116297446832510348366242364052856036227081632720⟩ ⟨false, 0⟩ ⟨false,
  733117788034625881375117842423779354778623532232571863056634461829326461066⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1547_2400 : bothLoop evalE (oGrid.idx 1547) (oGrid.dm 1547) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1547) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  733117788034625881375117842423779354778623532232571863056634461829326461066⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1547 : oGrid.row evalE 1547 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1547_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1547_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1547_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1547_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1547_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1547_2000).1
    (bothLoop_sound b_1547_2400).1))))))

theorem n_row_1547 : nGrid.row evalE 1547 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1547_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1547_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1547_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1547_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1547_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1547_2000).2 (bothLoop_sound b_1547_2400).2))))))

end SandierSerfaty.CertData.Box
