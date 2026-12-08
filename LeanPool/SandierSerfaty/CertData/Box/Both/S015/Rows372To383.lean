/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 372–383

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_372_0 : bothSeg evalE (oGrid.idx 372) (oGrid.dm 372) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 372) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1172816012442539723634265039087271806934075879707546227224139439804393670170⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_372_400 : bothSeg evalE (oGrid.idx 372) (oGrid.dm 372) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 372) oGrid.kl oGrid.kr 400 400 ⟨false,
  1172816012442539723634265039087271806934075879707546227224139439804393670170⟩ ⟨false, 0⟩ ⟨false,
  1876098975126320626411245667086229127300710132153419794293850962584081950938⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_372_800 : bothSeg evalE (oGrid.idx 372) (oGrid.dm 372) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 372) oGrid.kl oGrid.kr 400 800 ⟨false,
  1876098975126320626411245667086229127300710132153419794293850962584081950938⟩ ⟨false, 0⟩ ⟨false,
  2090471652559906029760749716243935036296669510743649082916988886015940913510⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_372_1200 : bothSeg evalE (oGrid.idx 372) (oGrid.dm 372) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 372) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2090471652559906029760749716243935036296669510743649082916988886015940913510⟩ ⟨false, 0⟩ ⟨false,
  2053264249234595236649497455265628086752192206790242567627063989602216823020⟩ ⟨false,
  44880195141924889150693101088092128229840210788658023181465089910842758292⟩ = true := by
  decide +kernel

theorem b_372_1600 : bothSeg evalE (oGrid.idx 372) (oGrid.dm 372) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 372) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2053264249234595236649497455265628086752192206790242567627063989602216823020⟩ ⟨false,
  44880195141924889150693101088092128229840210788658023181465089910842758292⟩ ⟨false,
  1910317887114245269034358125765947837855297133300296694397604643423131480780⟩ ⟨false,
  187826557262274856765832430587772377126735284278603896410924436089928100532⟩ = true := by
  decide +kernel

theorem b_372_2000 : bothSeg evalE (oGrid.idx 372) (oGrid.dm 372) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 372) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1910317887114245269034358125765947837855297133300296694397604643423131480780⟩ ⟨false,
  187826557262274856765832430587772377126735284278603896410924436089928100532⟩ ⟨false,
  1910476575878538741465388109370492327173937927326844242401040204198678722390⟩ ⟨false,
  195094835745482191899836725066250074464781019919127758578403984474835895440⟩ = true := by
  decide +kernel

theorem b_372_2400 : bothLoop evalE (oGrid.idx 372) (oGrid.dm 372) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 372) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1910476575878538741465388109370492327173937927326844242401040204198678722390⟩ ⟨false,
  195094835745482191899836725066250074464781019919127758578403984474835895440⟩ = true := by
  decide +kernel

theorem o_row_372 : oGrid.row evalE 372 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_372_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_372_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_372_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_372_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_372_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_372_2000).1
    (bothLoop_sound b_372_2400).1))))))

theorem n_row_372 : nGrid.row evalE 372 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_372_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_372_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_372_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_372_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_372_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_372_2000).2 (bothLoop_sound b_372_2400).2))))))

theorem b_373_0 : bothSeg evalE (oGrid.idx 373) (oGrid.dm 373) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 373) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1167197554171787442548416051836139468107828575050758543783935782494539640360⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_373_400 : bothSeg evalE (oGrid.idx 373) (oGrid.dm 373) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 373) oGrid.kl oGrid.kr 400 400 ⟨false,
  1167197554171787442548416051836139468107828575050758543783935782494539640360⟩ ⟨false, 0⟩ ⟨false,
  1866873161060682632539788492288738069233435187428738194518280773158912200954⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_373_800 : bothSeg evalE (oGrid.idx 373) (oGrid.dm 373) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 373) oGrid.kl oGrid.kr 400 800 ⟨false,
  1866873161060682632539788492288738069233435187428738194518280773158912200954⟩ ⟨false, 0⟩ ⟨false,
  2079755600455464984336292649696291268180533947843826659825604065738613313800⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_373_1200 : bothSeg evalE (oGrid.idx 373) (oGrid.dm 373) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 373) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2079755600455464984336292649696291268180533947843826659825604065738613313800⟩ ⟨false, 0⟩ ⟨false,
  2041950302761046936936151486418130523257343663712733290467371789983750111606⟩ ⟨false,
  45306938504253185913696159609467281742233952850608464581483548338046095894⟩ = true := by
  decide +kernel

theorem b_373_1600 : bothSeg evalE (oGrid.idx 373) (oGrid.dm 373) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 373) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2041950302761046936936151486418130523257343663712733290467371789983750111606⟩ ⟨false,
  45306938504253185913696159609467281742233952850608464581483548338046095894⟩ ⟨false,
  1899505547632583610978797232712204197503667275799672549374374552019103468470⟩ ⟨false,
  187751693632716511871050413315393607495910340763669205674480786302692739030⟩ = true := by
  decide +kernel

theorem b_373_2000 : bothSeg evalE (oGrid.idx 373) (oGrid.dm 373) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 373) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1899505547632583610978797232712204197503667275799672549374374552019103468470⟩ ⟨false,
  187751693632716511871050413315393607495910340763669205674480786302692739030⟩ ⟨false,
  1899707582922350758405377731132349679167738071370015283624078426074979093972⟩ ⟨false,
  194992616047650267796435524049827311926432060408022000853661620611803990034⟩ = true := by
  decide +kernel

theorem b_373_2400 : bothLoop evalE (oGrid.idx 373) (oGrid.dm 373) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 373) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1899707582922350758405377731132349679167738071370015283624078426074979093972⟩ ⟨false,
  194992616047650267796435524049827311926432060408022000853661620611803990034⟩ = true := by
  decide +kernel

theorem o_row_373 : oGrid.row evalE 373 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_373_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_373_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_373_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_373_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_373_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_373_2000).1
    (bothLoop_sound b_373_2400).1))))))

theorem n_row_373 : nGrid.row evalE 373 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_373_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_373_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_373_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_373_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_373_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_373_2000).2 (bothLoop_sound b_373_2400).2))))))

theorem b_374_0 : bothSeg evalE (oGrid.idx 374) (oGrid.dm 374) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 374) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1161598340661282070688515545724376954657987781756737385041486929484170261980⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_374_400 : bothSeg evalE (oGrid.idx 374) (oGrid.dm 374) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 374) oGrid.kl oGrid.kr 400 400 ⟨false,
  1161598340661282070688515545724376954657987781756737385041486929484170261980⟩ ⟨false, 0⟩ ⟨false,
  1857678602246941248741976820673493248762625765824479477269626860907832629510⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_374_800 : bothSeg evalE (oGrid.idx 374) (oGrid.dm 374) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 374) oGrid.kl oGrid.kr 400 800 ⟨false,
  1857678602246941248741976820673493248762625765824479477269626860907832629510⟩ ⟨false, 0⟩ ⟨false,
  2069075891799732880039000452780456909127569537560512494652310953527353720418⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_374_1200 : bothSeg evalE (oGrid.idx 374) (oGrid.dm 374) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 374) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2069075891799732880039000452780456909127569537560512494652310953527353720418⟩ ⟨false, 0⟩ ⟨false,
  2030669679761139533736295727582175212811191316742434473554278083197665244796⟩ ⟨false,
  45738968640343959999381981521317365147766809369525957955824323184422762962⟩ = true := by
  decide +kernel

theorem b_374_1600 : bothSeg evalE (oGrid.idx 374) (oGrid.dm 374) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 374) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2030669679761139533736295727582175212811191316742434473554278083197665244796⟩ ⟨false,
  45738968640343959999381981521317365147766809369525957955824323184422762962⟩ ⟨false,
  1888732162562668543242661685662100367895446942107387230086351437221838561652⟩ ⟨false,
  187676485838814950493016023441392210063511184004573201423750969160249446106⟩ = true := by
  decide +kernel

theorem b_374_2000 : bothSeg evalE (oGrid.idx 374) (oGrid.dm 374) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 374) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1888732162562668543242661685662100367895446942107387230086351437221838561652⟩ ⟨false,
  187676485838814950493016023441392210063511184004573201423750969160249446106⟩ ⟨false,
  1888975914742353391621834184378836007854857539214548780403903635831721709138⟩ ⟨false,
  194891315441905686675096002165467053964310827519503560316296206642759783632⟩ = true := by
  decide +kernel

theorem b_374_2400 : bothLoop evalE (oGrid.idx 374) (oGrid.dm 374) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 374) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1888975914742353391621834184378836007854857539214548780403903635831721709138⟩ ⟨false,
  194891315441905686675096002165467053964310827519503560316296206642759783632⟩ = true := by
  decide +kernel

theorem o_row_374 : oGrid.row evalE 374 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_374_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_374_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_374_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_374_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_374_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_374_2000).1
    (bothLoop_sound b_374_2400).1))))))

theorem n_row_374 : nGrid.row evalE 374 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_374_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_374_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_374_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_374_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_374_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_374_2000).2 (bothLoop_sound b_374_2400).2))))))

theorem b_375_0 : bothSeg evalE (oGrid.idx 375) (oGrid.dm 375) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 375) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1156018312427289466981487465872364264321579302855055783433058845722312859432⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_375_400 : bothSeg evalE (oGrid.idx 375) (oGrid.dm 375) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 375) oGrid.kl oGrid.kr 400 400 ⟨false,
  1156018312427289466981487465872364264321579302855055783433058845722312859432⟩ ⟨false, 0⟩ ⟨false,
  1848515228075059632424183283876741434987310136043081519695803089706572723158⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_375_800 : bothSeg evalE (oGrid.idx 375) (oGrid.dm 375) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 375) oGrid.kl oGrid.kr 400 800 ⟨false,
  1848515228075059632424183283876741434987310136043081519695803089706572723158⟩ ⟨false, 0⟩ ⟨false,
  2058432598354098603153313412544237479686756809084269334501584763381615644390⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_375_1200 : bothSeg evalE (oGrid.idx 375) (oGrid.dm 375) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 375) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2058432598354098603153313412544237479686756809084269334501584763381615644390⟩ ⟨false, 0⟩ ⟨false,
  2019422692987742879199416350124477198463945583625807380515520770491418762140⟩ ⟨false,
  46175694069468067501210712931639001379745062315012139635529376805727127144⟩ = true := by
  decide +kernel

theorem b_375_1600 : bothSeg evalE (oGrid.idx 375) (oGrid.dm 375) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 375) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2019422692987742879199416350124477198463945583625807380515520770491418762140⟩ ⟨false,
  46175694069468067501210712931639001379745062315012139635529376805727127144⟩ ⟨false,
  1877997906864513528125296672286335701918840700055423897168245736727228200128⟩ ⟨false,
  187600480192697418575330390769780497924849945885395622982804410569917689156⟩ = true := by
  decide +kernel

theorem b_375_2000 : bothSeg evalE (oGrid.idx 375) (oGrid.dm 375) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 375) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1877997906864513528125296672286335701918840700055423897168245736727228200128⟩ ⟨false,
  187600480192697418575330390769780497924849945885395622982804410569917689156⟩ ⟨false,
  1878281743079507537386293529475812780637829554690711625141535225891273286840⟩ ⟨false,
  194790292312009254071732611532543843694353421665561328360397003244987009542⟩ = true := by
  decide +kernel

theorem b_375_2400 : bothLoop evalE (oGrid.idx 375) (oGrid.dm 375) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 375) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1878281743079507537386293529475812780637829554690711625141535225891273286840⟩ ⟨false,
  194790292312009254071732611532543843694353421665561328360397003244987009542⟩ = true := by
  decide +kernel

theorem o_row_375 : oGrid.row evalE 375 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_375_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_375_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_375_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_375_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_375_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_375_2000).1
    (bothLoop_sound b_375_2400).1))))))

theorem n_row_375 : nGrid.row evalE 375 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_375_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_375_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_375_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_375_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_375_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_375_2000).2 (bothLoop_sound b_375_2400).2))))))

theorem b_376_0 : bothSeg evalE (oGrid.idx 376) (oGrid.dm 376) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 376) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1150457433340567171581674986818985120160325627524127314634635645776514802712⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_376_400 : bothSeg evalE (oGrid.idx 376) (oGrid.dm 376) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 376) oGrid.kl oGrid.kr 400 400 ⟨false,
  1150457433340567171581674986818985120160325627524127314634635645776514802712⟩ ⟨false, 0⟩ ⟨false,
  1839382959824248280255929717249523751802208010359896921798449325710261406778⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_376_800 : bothSeg evalE (oGrid.idx 376) (oGrid.dm 376) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 376) oGrid.kl oGrid.kr 400 800 ⟨false,
  1839382959824248280255929717249523751802208010359896921798449325710261406778⟩ ⟨false, 0⟩ ⟨false,
  2047825610387800929710764283064025523978659216451235900097855299519053662122⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_376_1200 : bothSeg evalE (oGrid.idx 376) (oGrid.dm 376) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 376) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2047825610387800929710764283064025523978659216451235900097855299519053662122⟩ ⟨false, 0⟩ ⟨false,
  2008209334296669949435051393459957332266487314688650012968789675588769621124⟩ ⟨false,
  46617398837607304470365490845536991992350951321760479800697064422236931626⟩ = true := by
  decide +kernel

theorem b_376_1600 : bothSeg evalE (oGrid.idx 376) (oGrid.dm 376) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 376) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2008209334296669949435051393459957332266487314688650012968789675588769621124⟩ ⟨false,
  46617398837607304470365490845536991992350951321760479800697064422236931626⟩ ⟨false,
  1867302594970922765253132819108640257990518315956539868646600202988303670926⟩ ⟨false,
  187524138163354488652284065196854066268319950053870624122886537022702881824⟩ = true := by
  decide +kernel

theorem b_376_2000 : bothSeg evalE (oGrid.idx 376) (oGrid.dm 376) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 376) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1867302594970922765253132819108640257990518315956539868646600202988303670926⟩ ⟨false,
  187524138163354488652284065196854066268319950053870624122886537022702881824⟩ ⟨false,
  1867624977214970592623902552718340839498314554425114287128714359364529338088⟩ ⟨false,
  194691453836575129110198435392480554713677125725330036956599241888807068448⟩ = true := by
  decide +kernel

theorem b_376_2400 : bothLoop evalE (oGrid.idx 376) (oGrid.dm 376) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 376) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1867624977214970592623902552718340839498314554425114287128714359364529338088⟩ ⟨false,
  194691453836575129110198435392480554713677125725330036956599241888807068448⟩ = true := by
  decide +kernel

theorem o_row_376 : oGrid.row evalE 376 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_376_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_376_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_376_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_376_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_376_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_376_2000).1
    (bothLoop_sound b_376_2400).1))))))

theorem n_row_376 : nGrid.row evalE 376 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_376_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_376_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_376_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_376_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_376_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_376_2000).2 (bothLoop_sound b_376_2400).2))))))

theorem b_377_0 : bothSeg evalE (oGrid.idx 377) (oGrid.dm 377) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 377) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1144915646564394474651650361137818811986029603986178681084372004965895867620⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_377_400 : bothSeg evalE (oGrid.idx 377) (oGrid.dm 377) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 377) oGrid.kl oGrid.kr 400 400 ⟨false,
  1144915646564394474651650361137818811986029603986178681084372004965895867620⟩ ⟨false, 0⟩ ⟨false,
  1830281725758988070871089282976342417504822116759492493353687050745920248972⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_377_800 : bothSeg evalE (oGrid.idx 377) (oGrid.dm 377) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 377) oGrid.kl oGrid.kr 400 800 ⟨false,
  1830281725758988070871089282976342417504822116759492493353687050745920248972⟩ ⟨false, 0⟩ ⟨false,
  2037254751355745426590079184985899337548984619406868006329229959498184482306⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_377_1200 : bothSeg evalE (oGrid.idx 377) (oGrid.dm 377) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 377) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2037254751355745426590079184985899337548984619406868006329229959498184482306⟩ ⟨false, 0⟩ ⟨false,
  1997029497422251736513365204029739020652318308430549996268839372181567835960⟩ ⟨false,
  47063824400720187937144222482754913914479864639571673693673061122383738632⟩ = true := by
  decide +kernel

theorem b_377_1600 : bothSeg evalE (oGrid.idx 377) (oGrid.dm 377) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 377) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1997029497422251736513365204029739020652318308430549996268839372181567835960⟩ ⟨false,
  47063824400720187937144222482754913914479864639571673693673061122383738632⟩ ⟨false,
  1856645886813014244044967179908386529956625649856322579074710348457668503138⟩ ⟨false,
  187447435009957680405542246604107404610172523213799090887802084846283071454⟩ = true := by
  decide +kernel

theorem b_377_2000 : bothSeg evalE (oGrid.idx 377) (oGrid.dm 377) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 377) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1856645886813014244044967179908386529956625649856322579074710348457668503138⟩ ⟨false,
  187447435009957680405542246604107404610172523213799090887802084846283071454⟩ ⟨false,
  1857005323891461121948981185195940004825350331421145422137623698653454006920⟩ ⟨false,
  194593238090800185091757909396260917280867561451807913610604833242758991170⟩ = true := by
  decide +kernel

theorem b_377_2400 : bothLoop evalE (oGrid.idx 377) (oGrid.dm 377) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 377) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1857005323891461121948981185195940004825350331421145422137623698653454006920⟩ ⟨false,
  194593238090800185091757909396260917280867561451807913610604833242758991170⟩ = true := by
  decide +kernel

theorem o_row_377 : oGrid.row evalE 377 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_377_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_377_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_377_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_377_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_377_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_377_2000).1
    (bothLoop_sound b_377_2400).1))))))

theorem n_row_377 : nGrid.row evalE 377 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_377_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_377_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_377_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_377_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_377_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_377_2000).2 (bothLoop_sound b_377_2400).2))))))

theorem b_378_0 : bothSeg evalE (oGrid.idx 378) (oGrid.dm 378) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 378) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1139392899092037558732800569408272739104727558207006160357726180655659643406⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_378_400 : bothSeg evalE (oGrid.idx 378) (oGrid.dm 378) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 378) oGrid.kl oGrid.kr 400 400 ⟨false,
  1139392899092037558732800569408272739104727558207006160357726180655659643406⟩ ⟨false, 0⟩ ⟨false,
  1821211442659639113059467780635330485847731693108316825013872369960905916250⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_378_800 : bothSeg evalE (oGrid.idx 378) (oGrid.dm 378) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 378) oGrid.kl oGrid.kr 400 800 ⟨false,
  1821211442659639113059467780635330485847731693108316825013872369960905916250⟩ ⟨false, 0⟩ ⟨false,
  2026720054349326612075616060734380104060484279427539896153122606923250474390⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_378_1200 : bothSeg evalE (oGrid.idx 378) (oGrid.dm 378) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 378) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2026720054349326612075616060734380104060484279427539896153122606923250474390⟩ ⟨false, 0⟩ ⟨false,
  1985883329919584314381790928422841630634980180019016034281184078580194496288⟩ ⟨false,
  47514755778271494951662703120736000019682732920985557304574038659111022112⟩ = true := by
  decide +kernel

theorem b_378_1600 : bothSeg evalE (oGrid.idx 378) (oGrid.dm 378) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 378) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1985883329919584314381790928422841630634980180019016034281184078580194496288⟩ ⟨false,
  47514755778271494951662703120736000019682732920985557304574038659111022112⟩ ⟨false,
  1846027958479284208151234791638907820268704013339637616750572312256453201590⟩ ⟨false,
  187370127218571601182218839904669810385958899600363974835185804982852316810⟩ = true := by
  decide +kernel

theorem b_378_2000 : bothSeg evalE (oGrid.idx 378) (oGrid.dm 378) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 378) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1846027958479284208151234791638907820268704013339637616750572312256453201590⟩ ⟨false,
  187370127218571601182218839904669810385958899600363974835185804982852316810⟩ ⟨false,
  1846422991573340684282100540252905002908192243980867179590068257783545387174⟩ ⟨false,
  194495355023385448813018207901552861269424643790335221480089169050023351080⟩ = true := by
  decide +kernel

theorem b_378_2400 : bothLoop evalE (oGrid.idx 378) (oGrid.dm 378) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 378) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1846422991573340684282100540252905002908192243980867179590068257783545387174⟩ ⟨false,
  194495355023385448813018207901552861269424643790335221480089169050023351080⟩ = true := by
  decide +kernel

theorem o_row_378 : oGrid.row evalE 378 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_378_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_378_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_378_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_378_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_378_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_378_2000).1
    (bothLoop_sound b_378_2400).1))))))

theorem n_row_378 : nGrid.row evalE 378 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_378_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_378_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_378_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_378_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_378_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_378_2000).2 (bothLoop_sound b_378_2400).2))))))

theorem b_379_0 : bothSeg evalE (oGrid.idx 379) (oGrid.dm 379) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 379) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1133889145252961210806704805088935742788367592483246780146669648323869097520⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_379_400 : bothSeg evalE (oGrid.idx 379) (oGrid.dm 379) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 379) oGrid.kl oGrid.kr 400 400 ⟨false,
  1133889145252961210806704805088935742788367592483246780146669648323869097520⟩ ⟨false, 0⟩ ⟨false,
  1812172045216664671887624347166793789366322081373028778855148852797625543030⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_379_800 : bothSeg evalE (oGrid.idx 379) (oGrid.dm 379) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 379) oGrid.kl oGrid.kr 400 800 ⟨false,
  1812172045216664671887624347166793789366322081373028778855148852797625543030⟩ ⟨false, 0⟩ ⟨false,
  2016221399814048696174414122163607663318398712138368100782184986220192582034⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_379_1200 : bothSeg evalE (oGrid.idx 379) (oGrid.dm 379) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 379) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2016221399814048696174414122163607663318398712138368100782184986220192582034⟩ ⟨false, 0⟩ ⟨false,
  1974771338448790789004462769735091981074566535830029988150252077323439404304⟩ ⟨false,
  47969811498833411829503677522271880732739090185887540540574260361575141056⟩ = true := by
  decide +kernel

theorem b_379_1600 : bothSeg evalE (oGrid.idx 379) (oGrid.dm 379) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 379) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1974771338448790789004462769735091981074566535830029988150252077323439404304⟩ ⟨false,
  47969811498833411829503677522271880732739090185887540540574260361575141056⟩ ⟨false,
  1835449147051661547966413744162250816385901116798285618807533854847828009814⟩ ⟨false,
  187292002895962652867552703095113045421404509217631909883292482837186535546⟩ = true := by
  decide +kernel

theorem b_379_2000 : bothSeg evalE (oGrid.idx 379) (oGrid.dm 379) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 379) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1835449147051661547966413744162250816385901116798285618807533854847828009814⟩ ⟨false,
  187292002895962652867552703095113045421404509217631909883292482837186535546⟩ ⟨false,
  1835878382906235759619083120116881161453132933518824826573797892432092374200⟩ ⟨false,
  194399436467223309056607088408545144712454595733782155930231004359254455140⟩ = true := by
  decide +kernel

theorem b_379_2400 : bothLoop evalE (oGrid.idx 379) (oGrid.dm 379) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 379) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1835878382906235759619083120116881161453132933518824826573797892432092374200⟩ ⟨false,
  194399436467223309056607088408545144712454595733782155930231004359254455140⟩ = true := by
  decide +kernel

theorem o_row_379 : oGrid.row evalE 379 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_379_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_379_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_379_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_379_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_379_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_379_2000).1
    (bothLoop_sound b_379_2400).1))))))

theorem n_row_379 : nGrid.row evalE 379 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_379_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_379_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_379_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_379_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_379_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_379_2000).2 (bothLoop_sound b_379_2400).2))))))

theorem b_380_0 : bothSeg evalE (oGrid.idx 380) (oGrid.dm 380) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 380) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1128404333918151022220071238666974018819981549949174543045832130411188103550⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_380_400 : bothSeg evalE (oGrid.idx 380) (oGrid.dm 380) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 380) oGrid.kl oGrid.kr 400 400 ⟨false,
  1128404333918151022220071238666974018819981549949174543045832130411188103550⟩ ⟨false, 0⟩ ⟨false,
  1803163454652538028748337575983360967929681903471342044595370158769007606484⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_380_800 : bothSeg evalE (oGrid.idx 380) (oGrid.dm 380) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 380) oGrid.kl oGrid.kr 400 800 ⟨false,
  1803163454652538028748337575983360967929681903471342044595370158769007606484⟩ ⟨false, 0⟩ ⟨false,
  2005758634662351272308034461820991988934944351457452248419591584969559100240⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_380_1200 : bothSeg evalE (oGrid.idx 380) (oGrid.dm 380) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 380) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2005758634662351272308034461820991988934944351457452248419591584969559100240⟩ ⟨false, 0⟩ ⟨false,
  1963693248668450202267222269003655891991318365685627227674174364613886666834⟩ ⟨false,
  48429310396124815728710095527036489581261207302410479083464464550130724314⟩ = true := by
  decide +kernel

theorem b_380_1600 : bothSeg evalE (oGrid.idx 380) (oGrid.dm 380) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 380) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1963693248668450202267222269003655891991318365685627227674174364613886666834⟩ ⟨false,
  48429310396124815728710095527036489581261207302410479083464464550130724314⟩ ⟨false,
  1824908899606305326316710217170108840544997435986748249968988925442381232808⟩ ⟨false,
  187213659458269691679222147360583541027582137001289456788649903721636158340⟩ = true := by
  decide +kernel

theorem b_380_2000 : bothSeg evalE (oGrid.idx 380) (oGrid.dm 380) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 380) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1824908899606305326316710217170108840544997435986748249968988925442381232808⟩ ⟨false,
  187213659458269691679222147360583541027582137001289456788649903721636158340⟩ ⟨false,
  1825370982579720045162704763199428495897509732884130551772120772939833156654⟩ ⟨false,
  194304028952743705951371891273685699923163682817040709882913538936408748532⟩ = true := by
  decide +kernel

theorem b_380_2400 : bothLoop evalE (oGrid.idx 380) (oGrid.dm 380) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 380) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1825370982579720045162704763199428495897509732884130551772120772939833156654⟩ ⟨false,
  194304028952743705951371891273685699923163682817040709882913538936408748532⟩ = true := by
  decide +kernel

theorem o_row_380 : oGrid.row evalE 380 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_380_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_380_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_380_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_380_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_380_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_380_2000).1
    (bothLoop_sound b_380_2400).1))))))

theorem n_row_380 : nGrid.row evalE 380 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_380_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_380_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_380_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_380_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_380_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_380_2000).2 (bothLoop_sound b_380_2400).2))))))

theorem b_381_0 : bothSeg evalE (oGrid.idx 381) (oGrid.dm 381) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 381) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1122938415512038084847616568095879705723426209003583947642669743145883267280⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_381_400 : bothSeg evalE (oGrid.idx 381) (oGrid.dm 381) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 381) oGrid.kl oGrid.kr 400 400 ⟨false,
  1122938415512038084847616568095879705723426209003583947642669743145883267280⟩ ⟨false, 0⟩ ⟨false,
  1794185597139188468227509087791713052678882380103313453306152067331931655648⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_381_800 : bothSeg evalE (oGrid.idx 381) (oGrid.dm 381) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 381) oGrid.kl oGrid.kr 400 800 ⟨false,
  1794185597139188468227509087791713052678882380103313453306152067331931655648⟩ ⟨false, 0⟩ ⟨false,
  1995331754194678825918700492102477804226811550684297971705079680589689315900⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_381_1200 : bothSeg evalE (oGrid.idx 381) (oGrid.dm 381) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 381) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1995331754194678825918700492102477804226811550684297971705079680589689315900⟩ ⟨false, 0⟩ ⟨false,
  1952649086513826227604703341283186440570204201425227901397737158369114524296⟩ ⟨false,
  48892681819718384985483829516169498777112927313084404416847058731046908240⟩ = true := by
  decide +kernel

theorem b_381_1600 : bothSeg evalE (oGrid.idx 381) (oGrid.dm 381) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 381) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1952649086513826227604703341283186440570204201425227901397737158369114524296⟩ ⟨false,
  48892681819718384985483829516169498777112927313084404416847058731046908240⟩ ⟨false,
  1814407057247384025924498959037982795688739480546715235189100769780314473184⟩ ⟨false,
  187134711086160586665688211761373143658577648191597070625483447319846959352⟩ = true := by
  decide +kernel

theorem b_381_2000 : bothSeg evalE (oGrid.idx 381) (oGrid.dm 381) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 381) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1814407057247384025924498959037982795688739480546715235189100769780314473184⟩ ⟨false,
  187134711086160586665688211761373143658577648191597070625483447319846959352⟩ ⟨false,
  1814900712223361944585941945731680250577051966094349104847898307373578168446⟩ ⟨false,
  194208704063129415318500814883666909835970056205589981480845601004117579050⟩ = true := by
  decide +kernel

theorem b_381_2400 : bothLoop evalE (oGrid.idx 381) (oGrid.dm 381) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 381) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1814900712223361944585941945731680250577051966094349104847898307373578168446⟩ ⟨false,
  194208704063129415318500814883666909835970056205589981480845601004117579050⟩ = true := by
  decide +kernel

theorem o_row_381 : oGrid.row evalE 381 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_381_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_381_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_381_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_381_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_381_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_381_2000).1
    (bothLoop_sound b_381_2400).1))))))

theorem n_row_381 : nGrid.row evalE 381 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_381_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_381_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_381_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_381_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_381_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_381_2000).2 (bothLoop_sound b_381_2400).2))))))

theorem b_382_0 : bothSeg evalE (oGrid.idx 382) (oGrid.dm 382) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 382) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1117491339404773961691140741693997815739213537599763665012792816608579579880⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_382_400 : bothSeg evalE (oGrid.idx 382) (oGrid.dm 382) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 382) oGrid.kl oGrid.kr 400 400 ⟨false,
  1117491339404773961691140741693997815739213537599763665012792816608579579880⟩ ⟨false, 0⟩ ⟨false,
  1785238385003496831290828336170540675982113043503726480169426819966769909096⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_382_800 : bothSeg evalE (oGrid.idx 382) (oGrid.dm 382) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 382) oGrid.kl oGrid.kr 400 800 ⟨false,
  1785238385003496831290828336170540675982113043503726480169426819966769909096⟩ ⟨false, 0⟩ ⟨false,
  1984940675391706931839202901415842739289782775082122888588416941813469371734⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_382_1200 : bothSeg evalE (oGrid.idx 382) (oGrid.dm 382) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 382) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1984940675391706931839202901415842739289782775082122888588416941813469371734⟩ ⟨false, 0⟩ ⟨false,
  1941639074194484449622179457564906613733329070456949398782076358848700620956⟩ ⟨false,
  49359656607523796437393119208305012265222426411981419138320329008677237628⟩ = true := by
  decide +kernel

theorem b_382_1600 : bothSeg evalE (oGrid.idx 382) (oGrid.dm 382) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 382) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1941639074194484449622179457564906613733329070456949398782076358848700620956⟩ ⟨false,
  49359656607523796437393119208305012265222426411981419138320329008677237628⟩ ⟨false,
  1803943638656559773858304078636865956420150452163236804692959344844131452532⟩ ⟨false,
  187055092145448472201268498136345669578401044705694013227437343013246406052⟩ = true := by
  decide +kernel

theorem b_382_2000 : bothSeg evalE (oGrid.idx 382) (oGrid.dm 382) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 382) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1803943638656559773858304078636865956420150452163236804692959344844131452532⟩ ⟨false,
  187055092145448472201268498136345669578401044705694013227437343013246406052⟩ ⟨false,
  1804467620926569479618824555685758937256161159046555223065771122645713791636⟩ ⟨false,
  194115066960715678226161062207413021802579625742272765795516929236885719602⟩ = true := by
  decide +kernel

theorem b_382_2400 : bothLoop evalE (oGrid.idx 382) (oGrid.dm 382) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 382) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1804467620926569479618824555685758937256161159046555223065771122645713791636⟩ ⟨false,
  194115066960715678226161062207413021802579625742272765795516929236885719602⟩ = true := by
  decide +kernel

theorem o_row_382 : oGrid.row evalE 382 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_382_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_382_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_382_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_382_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_382_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_382_2000).1
    (bothLoop_sound b_382_2400).1))))))

theorem n_row_382 : nGrid.row evalE 382 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_382_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_382_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_382_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_382_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_382_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_382_2000).2 (bothLoop_sound b_382_2400).2))))))

theorem b_383_0 : bothSeg evalE (oGrid.idx 383) (oGrid.dm 383) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 383) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1112063056210044036584928947889609927472675869969672794551504198489665907500⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_383_400 : bothSeg evalE (oGrid.idx 383) (oGrid.dm 383) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 383) oGrid.kl oGrid.kr 400 400 ⟨false,
  1112063056210044036584928947889609927472675869969672794551504198489665907500⟩ ⟨false, 0⟩ ⟨false,
  1776321757022263176260641048601015425782279963857263810681160526665006390910⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_383_800 : bothSeg evalE (oGrid.idx 383) (oGrid.dm 383) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 383) oGrid.kl oGrid.kr 400 800 ⟨false,
  1776321757022263176260641048601015425782279963857263810681160526665006390910⟩ ⟨false, 0⟩ ⟨false,
  1974585260204013450759127065546329093475916576653290856106705360019402823310⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_383_1200 : bothSeg evalE (oGrid.idx 383) (oGrid.dm 383) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 383) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1974585260204013450759127065546329093475916576653290856106705360019402823310⟩ ⟨false, 0⟩ ⟨false,
  1930663156408951562461934943759782862851180898745476548132674608675205367150⟩ ⟨false,
  49830464968442752061461595760898606189487248383018407335924116204729613964⟩ = true := by
  decide +kernel

theorem b_383_1600 : bothSeg evalE (oGrid.idx 383) (oGrid.dm 383) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 383) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1930663156408951562461934943759782862851180898745476548132674608675205367150⟩ ⟨false,
  49830464968442752061461595760898606189487248383018407335924116204729613964⟩ ⟨false,
  1793518438558451772015981685016256755305351064630659969933962303637703451746⟩ ⟨false,
  186975182818942542507414854504424713735317082497834985534636421242231529368⟩ = true := by
  decide +kernel

theorem b_383_2000 : bothSeg evalE (oGrid.idx 383) (oGrid.dm 383) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 383) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1793518438558451772015981685016256755305351064630659969933962303637703451746⟩ ⟨false,
  186975182818942542507414854504424713735317082497834985534636421242231529368⟩ ⟨false,
  1794071573692932852188521740644293996080551704776974323471993753116036731028⟩ ⟨false,
  194021748549360384015216331595147911521003196333142855299667974057224771692⟩ = true := by
  decide +kernel

theorem b_383_2400 : bothLoop evalE (oGrid.idx 383) (oGrid.dm 383) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 383) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1794071573692932852188521740644293996080551704776974323471993753116036731028⟩ ⟨false,
  194021748549360384015216331595147911521003196333142855299667974057224771692⟩ = true := by
  decide +kernel

theorem o_row_383 : oGrid.row evalE 383 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_383_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_383_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_383_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_383_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_383_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_383_2000).1
    (bothLoop_sound b_383_2400).1))))))

theorem n_row_383 : nGrid.row evalE 383 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_383_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_383_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_383_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_383_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_383_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_383_2000).2 (bothLoop_sound b_383_2400).2))))))

end SandierSerfaty.CertData.Box
