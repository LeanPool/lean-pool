/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 0–11

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_0_0 : bothSeg evalE (oGrid.idx 0) (oGrid.dm 0) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 0) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  5166672124925407542137365806751774355434277138302963309652216485304600977872⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_0_400 : bothSeg evalE (oGrid.idx 0) (oGrid.dm 0) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 0) oGrid.kl oGrid.kr 400 400 ⟨false,
  5166672124925407542137365806751774355434277138302963309652216485304600977872⟩ ⟨false, 0⟩ ⟨false,
  8289966313714565803220728766613301468051288494192291952102046702612615175780⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_0_800 : bothSeg evalE (oGrid.idx 0) (oGrid.dm 0) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 0) oGrid.kl oGrid.kr 400 800 ⟨false,
  8289966313714565803220728766613301468051288494192291952102046702612615175780⟩ ⟨false, 0⟩ ⟨false,
  9468521332661022518879043296037608349134567008744155509773757132909151675862⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_0_1200 : bothSeg evalE (oGrid.idx 0) (oGrid.dm 0) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 0) oGrid.kl oGrid.kr 400 1200 ⟨false,
  9468521332661022518879043296037608349134567008744155509773757132909151675862⟩ ⟨false, 0⟩ ⟨false,
  9704990149245256542566017578340330634456023077618510434491620938570962991966⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_0_1600 : bothSeg evalE (oGrid.idx 0) (oGrid.dm 0) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 0) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9704990149245256542566017578340330634456023077618510434491620938570962991966⟩ ⟨false, 0⟩ ⟨false,
  9550592835067294563075070099746275331652405756820164644481628617451049127366⟩ ⟨false,
  158054820816995875322415033254708475649919405855648810576120519037800775782⟩ = true := by
  decide +kernel

theorem b_0_2000 : bothSeg evalE (oGrid.idx 0) (oGrid.dm 0) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 0) oGrid.kl oGrid.kr 400 2000 ⟨false,
  9550592835067294563075070099746275331652405756820164644481628617451049127366⟩ ⟨false,
  158054820816995875322415033254708475649919405855648810576120519037800775782⟩ ⟨false,
  9442755155887732529674921372729469873712067482905869106711953286500410904962⟩ ⟨false,
  266159521362403781498654975717037004139118608240268059577417703986704274866⟩ = true := by
  decide +kernel

theorem b_0_2400 : bothLoop evalE (oGrid.idx 0) (oGrid.dm 0) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 0) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  9442755155887732529674921372729469873712067482905869106711953286500410904962⟩ ⟨false,
  266159521362403781498654975717037004139118608240268059577417703986704274866⟩ = true := by
  decide +kernel

theorem o_row_0 : oGrid.row evalE 0 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_0_0).1 (outerLoop_of_seg (m := 1979) (bothSeg_sound
    b_0_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_0_800).1 (outerLoop_of_seg (m := 1179)
    (bothSeg_sound b_0_1200).1 (outerLoop_of_seg (m := 779) (bothSeg_sound b_0_1600).1
    (outerLoop_of_seg (m := 379) (bothSeg_sound b_0_2000).1 (bothLoop_sound b_0_2400).1))))))

theorem n_row_0 : nGrid.row evalE 0 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_0_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_0_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_0_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_0_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_0_1600).2 (negLoop_of_seg
    (m := 379) (bothSeg_sound b_0_2000).2 (bothLoop_sound b_0_2400).2))))))

theorem b_1_0 : bothSeg evalE (oGrid.idx 1) (oGrid.dm 1) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 1) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  5148871775945089286863679395217577172718651445736835489605677270713850690060⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1_400 : bothSeg evalE (oGrid.idx 1) (oGrid.dm 1) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 1) oGrid.kl oGrid.kr 400 400 ⟨false,
  5148871775945089286863679395217577172718651445736835489605677270713850690060⟩ ⟨false, 0⟩ ⟨false,
  8262076137798608257740300886727440371134598310447541676990569259557557887782⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1_800 : bothSeg evalE (oGrid.idx 1) (oGrid.dm 1) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 1) oGrid.kl oGrid.kr 400 800 ⟨false,
  8262076137798608257740300886727440371134598310447541676990569259557557887782⟩ ⟨false, 0⟩ ⟨false,
  9436882466183431230589496527731883022089233933625106308573880225240631792630⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1_1200 : bothSeg evalE (oGrid.idx 1) (oGrid.dm 1) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 1) oGrid.kl oGrid.kr 400 1200 ⟨false,
  9436882466183431230589496527731883022089233933625106308573880225240631792630⟩ ⟨false, 0⟩ ⟨false,
  9672346341526236242191079803734650209780387493138663049509241292714982159706⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1_1600 : bothSeg evalE (oGrid.idx 1) (oGrid.dm 1) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 1) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9672346341526236242191079803734650209780387493138663049509241292714982159706⟩ ⟨false, 0⟩ ⟨false,
  9517558688002344951913297714554229074988160281216117302632836488286601053290⟩ ⟨false,
  158377450281843775830738772122803221744225284281451966822895609912909143126⟩ = true := by
  decide +kernel

theorem b_1_2000 : bothSeg evalE (oGrid.idx 1) (oGrid.dm 1) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 1) oGrid.kl oGrid.kr 400 2000 ⟨false,
  9517558688002344951913297714554229074988160281216117302632836488286601053290⟩ ⟨false,
  158377450281843775830738772122803221744225284281451966822895609912909143126⟩ ⟨false,
  9410310891125538901188457359763991291174136369028394821679072453778545305126⟩ ⟨false,
  265899906684834721263341630614962622375004736693665436982941041722617688320⟩ = true := by
  decide +kernel

theorem b_1_2400 : bothLoop evalE (oGrid.idx 1) (oGrid.dm 1) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 1) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  9410310891125538901188457359763991291174136369028394821679072453778545305126⟩ ⟨false,
  265899906684834721263341630614962622375004736693665436982941041722617688320⟩ = true := by
  decide +kernel

theorem o_row_1 : oGrid.row evalE 1 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1_0).1 (outerLoop_of_seg (m := 1979) (bothSeg_sound
    b_1_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1_800).1 (outerLoop_of_seg (m := 1179)
    (bothSeg_sound b_1_1200).1 (outerLoop_of_seg (m := 779) (bothSeg_sound b_1_1600).1
    (outerLoop_of_seg (m := 379) (bothSeg_sound b_1_2000).1 (bothLoop_sound b_1_2400).1))))))

theorem n_row_1 : nGrid.row evalE 1 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_1_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1_1600).2 (negLoop_of_seg
    (m := 379) (bothSeg_sound b_1_2000).2 (bothLoop_sound b_1_2400).2))))))

theorem b_2_0 : bothSeg evalE (oGrid.idx 2) (oGrid.dm 2) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 2) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  5131123261968978199255492034800709355516469483116006832543870252310308331534⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_2_400 : bothSeg evalE (oGrid.idx 2) (oGrid.dm 2) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 2) oGrid.kl oGrid.kr 400 400 ⟨false,
  5131123261968978199255492034800709355516469483116006832543870252310308331534⟩ ⟨false, 0⟩ ⟨false,
  8234261170394224204230965160561644048897346987941745002663242005071971901496⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_2_800 : bothSeg evalE (oGrid.idx 2) (oGrid.dm 2) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 2) oGrid.kl oGrid.kr 400 800 ⟨false,
  8234261170394224204230965160561644048897346987941745002663242005071971901496⟩ ⟨false, 0⟩ ⟨false,
  9405324846031036853331739022043840201851649026517910236163819026497120804858⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_2_1200 : bothSeg evalE (oGrid.idx 2) (oGrid.dm 2) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 2) oGrid.kl oGrid.kr 400 1200 ⟨false,
  9405324846031036853331739022043840201851649026517910236163819026497120804858⟩ ⟨false, 0⟩ ⟨false,
  9639785219701560654278983483880660732676878722281663914577054537105575549584⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_2_1600 : bothSeg evalE (oGrid.idx 2) (oGrid.dm 2) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 2) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9639785219701560654278983483880660732676878722281663914577054537105575549584⟩ ⟨false, 0⟩ ⟨false,
  9484609809730166624736684761653932338364655985952183287429637800102731784964⟩ ⟨false,
  158697771222213425311523816542979000021486478228106119580173455152659529880⟩ = true := by
  decide +kernel

theorem b_2_2000 : bothSeg evalE (oGrid.idx 2) (oGrid.dm 2) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 2) oGrid.kl oGrid.kr 400 2000 ⟨false,
  9484609809730166624736684761653932338364655985952183287429637800102731784964⟩ ⟨false,
  158697771222213425311523816542979000021486478228106119580173455152659529880⟩ ⟨false,
  9377949582693830687466573703238491598927627055087039032717409062049707822236⟩ ⟨false,
  265640285097072498389249851530843662579353911910680651911242446141746375086⟩ = true := by
  decide +kernel

theorem b_2_2400 : bothLoop evalE (oGrid.idx 2) (oGrid.dm 2) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 2) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  9377949582693830687466573703238491598927627055087039032717409062049707822236⟩ ⟨false,
  265640285097072498389249851530843662579353911910680651911242446141746375086⟩ = true := by
  decide +kernel

theorem o_row_2 : oGrid.row evalE 2 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_2_0).1 (outerLoop_of_seg (m := 1979) (bothSeg_sound
    b_2_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_2_800).1 (outerLoop_of_seg (m := 1179)
    (bothSeg_sound b_2_1200).1 (outerLoop_of_seg (m := 779) (bothSeg_sound b_2_1600).1
    (outerLoop_of_seg (m := 379) (bothSeg_sound b_2_2000).1 (bothLoop_sound b_2_2400).1))))))

theorem n_row_2 : nGrid.row evalE 2 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_2_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_2_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_2_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_2_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_2_1600).2 (negLoop_of_seg
    (m := 379) (bothSeg_sound b_2_2000).2 (bothLoop_sound b_2_2400).2))))))

theorem b_3_0 : bothSeg evalE (oGrid.idx 3) (oGrid.dm 3) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 3) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  5113426408100330414966757509483132460441916475002451928155972404229908355294⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_3_400 : bothSeg evalE (oGrid.idx 3) (oGrid.dm 3) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 3) oGrid.kl oGrid.kr 400 400 ⟨false,
  5113426408100330414966757509483132460441916475002451928155972404229908355294⟩ ⟨false, 0⟩ ⟨false,
  8206521044333332592430046273065760922322009599551703273735754587450481500860⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_3_800 : bothSeg evalE (oGrid.idx 3) (oGrid.dm 3) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 3) oGrid.kl oGrid.kr 400 800 ⟨false,
  8206521044333332592430046273065760922322009599551703273735754587450481500860⟩ ⟨false, 0⟩ ⟨false,
  9373848114211070813654658302738138949050687759150386789600940829041855880988⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_3_1200 : bothSeg evalE (oGrid.idx 3) (oGrid.dm 3) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 3) oGrid.kl oGrid.kr 400 1200 ⟨false,
  9373848114211070813654658302738138949050687759150386789600940829041855880988⟩ ⟨false, 0⟩ ⟨false,
  9607306448752768275722643250981833046119626520165548637805361775369027053778⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_3_1600 : bothSeg evalE (oGrid.idx 3) (oGrid.dm 3) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 3) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9607306448752768275722643250981833046119626520165548637805361775369027053778⟩ ⟨false, 0⟩ ⟨false,
  9451745853947442197961588345410838710739323590751051028233470757466010666386⟩ ⟨false,
  159016047052117671223201429103755252114550260481132322147414170624991559830⟩ = true := by
  decide +kernel

theorem b_3_2000 : bothSeg evalE (oGrid.idx 3) (oGrid.dm 3) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 3) oGrid.kl oGrid.kr 400 2000 ⟨false,
  9451745853947442197961588345410838710739323590751051028233470757466010666386⟩ ⟨false,
  159016047052117671223201429103755252114550260481132322147414170624991559830⟩ ⟨false,
  9345670903032778979289626868666685438978803699378358570848764079584841767342⟩ ⟨false,
  265381051930318824527535266062848954565494431332996039775336849219257345552⟩ = true := by
  decide +kernel

theorem b_3_2400 : bothLoop evalE (oGrid.idx 3) (oGrid.dm 3) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 3) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  9345670903032778979289626868666685438978803699378358570848764079584841767342⟩ ⟨false,
  265381051930318824527535266062848954565494431332996039775336849219257345552⟩ = true := by
  decide +kernel

theorem o_row_3 : oGrid.row evalE 3 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_3_0).1 (outerLoop_of_seg (m := 1979) (bothSeg_sound
    b_3_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_3_800).1 (outerLoop_of_seg (m := 1179)
    (bothSeg_sound b_3_1200).1 (outerLoop_of_seg (m := 779) (bothSeg_sound b_3_1600).1
    (outerLoop_of_seg (m := 379) (bothSeg_sound b_3_2000).1 (bothLoop_sound b_3_2400).1))))))

theorem n_row_3 : nGrid.row evalE 3 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_3_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_3_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_3_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_3_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_3_1600).2 (negLoop_of_seg
    (m := 379) (bothSeg_sound b_3_2000).2 (bothLoop_sound b_3_2400).2))))))

theorem b_4_0 : bothSeg evalE (oGrid.idx 4) (oGrid.dm 4) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 4) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  5095781180603939608812312398840726761531856100969079350172719015302674997066⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_4_400 : bothSeg evalE (oGrid.idx 4) (oGrid.dm 4) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 4) oGrid.kl oGrid.kr 400 400 ⟨false,
  5095781180603939608812312398840726761531856100969079350172719015302674997066⟩ ⟨false, 0⟩ ⟨false,
  8178855733513400634395426632982930777797016534777553603067945896135618745224⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_4_800 : bothSeg evalE (oGrid.idx 4) (oGrid.dm 4) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 4) oGrid.kl oGrid.kr 400 800 ⟨false,
  8178855733513400634395426632982930777797016534777553603067945896135618745224⟩ ⟨false, 0⟩ ⟨false,
  9342452245376011704011137344208006537311334754330331688406239753399719744364⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_4_1200 : bothSeg evalE (oGrid.idx 4) (oGrid.dm 4) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 4) oGrid.kl oGrid.kr 400 1200 ⟨false,
  9342452245376011704011137344208006537311334754330331688406239753399719744364⟩ ⟨false, 0⟩ ⟨false,
  9574909987590050372713373812380669142023383046187660728522360063031852187866⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_4_1600 : bothSeg evalE (oGrid.idx 4) (oGrid.dm 4) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 4) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9574909987590050372713373812380669142023383046187660728522360063031852187866⟩ ⟨false, 0⟩ ⟨false,
  9418966675963848556718514169183769379788324293677143155784219962066014824756⟩ ⟨false,
  159332865237969652772174517672937945323789088360700496114478672445467717040⟩ = true := by
  decide +kernel

theorem b_4_2000 : bothSeg evalE (oGrid.idx 4) (oGrid.dm 4) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 4) oGrid.kl oGrid.kr 400 2000 ⟨false,
  9418966675963848556718514169183769379788324293677143155784219962066014824756⟩ ⟨false,
  159332865237969652772174517672937945323789088360700496114478672445467717040⟩ ⟨false,
  9313474727022800175035733649493189747958986516717436148294017801779180883798⟩ ⟨false,
  265122642972247521524786623388943255884905421269377492757767451328478702718⟩ = true := by
  decide +kernel

theorem b_4_2400 : bothLoop evalE (oGrid.idx 4) (oGrid.dm 4) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 4) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  9313474727022800175035733649493189747958986516717436148294017801779180883798⟩ ⟨false,
  265122642972247521524786623388943255884905421269377492757767451328478702718⟩ = true := by
  decide +kernel

theorem o_row_4 : oGrid.row evalE 4 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_4_0).1 (outerLoop_of_seg (m := 1979) (bothSeg_sound
    b_4_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_4_800).1 (outerLoop_of_seg (m := 1179)
    (bothSeg_sound b_4_1200).1 (outerLoop_of_seg (m := 779) (bothSeg_sound b_4_1600).1
    (outerLoop_of_seg (m := 379) (bothSeg_sound b_4_2000).1 (bothLoop_sound b_4_2400).1))))))

theorem n_row_4 : nGrid.row evalE 4 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_4_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_4_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_4_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_4_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_4_1600).2 (negLoop_of_seg
    (m := 379) (bothSeg_sound b_4_2000).2 (bothLoop_sound b_4_2400).2))))))

theorem b_5_0 : bothSeg evalE (oGrid.idx 5) (oGrid.dm 5) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 5) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  5078187444889728238299576770754418816413263040625071810402646367372526298754⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_5_400 : bothSeg evalE (oGrid.idx 5) (oGrid.dm 5) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 5) oGrid.kl oGrid.kr 400 400 ⟨false,
  5078187444889728238299576770754418816413263040625071810402646367372526298754⟩ ⟨false, 0⟩ ⟨false,
  8151265001694005879462640893731454084349171607185000163901196806295501270682⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_5_800 : bothSeg evalE (oGrid.idx 5) (oGrid.dm 5) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 5) oGrid.kl oGrid.kr 400 800 ⟨false,
  8151265001694005879462640893731454084349171607185000163901196806295501270682⟩ ⟨false, 0⟩ ⟨false,
  9311136994579700727831645237885614354880523431436243663175690023006161636070⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_5_1200 : bothSeg evalE (oGrid.idx 5) (oGrid.dm 5) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 5) oGrid.kl oGrid.kr 400 1200 ⟨false,
  9311136994579700727831645237885614354880523431436243663175690023006161636070⟩ ⟨false, 0⟩ ⟨false,
  9542595616065027335854058242438029608176602979232120208509254610011456207618⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_5_1600 : bothSeg evalE (oGrid.idx 5) (oGrid.dm 5) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 5) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9542595616065027335854058242438029608176602979232120208509254610011456207618⟩ ⟨false, 0⟩ ⟨false,
  9386272140217066053041079318075167415163777409591707607533543129973257244862⟩ ⟨false,
  159647674112778310492512924006402900850781671971362823939061353160580896938⟩ = true := by
  decide +kernel

theorem b_5_2000 : bothSeg evalE (oGrid.idx 5) (oGrid.dm 5) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 5) oGrid.kl oGrid.kr 400 2000 ⟨false,
  9386272140217066053041079318075167415163777409591707607533543129973257244862⟩ ⟨false,
  159647674112778310492512924006402900850781671971362823939061353160580896938⟩ ⟨false,
  9281360829584266975514451308890083534717969892217664245717065272109874329378⟩ ⟨false,
  264864693009487668005152779662485246946491403459170499555128491356697494112⟩ = true := by
  decide +kernel

theorem b_5_2400 : bothLoop evalE (oGrid.idx 5) (oGrid.dm 5) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 5) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  9281360829584266975514451308890083534717969892217664245717065272109874329378⟩ ⟨false,
  264864693009487668005152779662485246946491403459170499555128491356697494112⟩ = true := by
  decide +kernel

theorem o_row_5 : oGrid.row evalE 5 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_5_0).1 (outerLoop_of_seg (m := 1979) (bothSeg_sound
    b_5_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_5_800).1 (outerLoop_of_seg (m := 1179)
    (bothSeg_sound b_5_1200).1 (outerLoop_of_seg (m := 779) (bothSeg_sound b_5_1600).1
    (outerLoop_of_seg (m := 379) (bothSeg_sound b_5_2000).1 (bothLoop_sound b_5_2400).1))))))

theorem n_row_5 : nGrid.row evalE 5 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_5_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_5_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_5_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_5_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_5_1600).2 (negLoop_of_seg
    (m := 379) (bothSeg_sound b_5_2000).2 (bothLoop_sound b_5_2400).2))))))

theorem b_6_0 : bothSeg evalE (oGrid.idx 6) (oGrid.dm 6) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 6) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  5060644965597995644288935236301287943321422115269900767670275419256298070520⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_6_400 : bothSeg evalE (oGrid.idx 6) (oGrid.dm 6) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 6) oGrid.kl oGrid.kr 400 400 ⟨false,
  5060644965597995644288935236301287943321422115269900767670275419256298070520⟩ ⟨false, 0⟩ ⟨false,
  8123748762757352211559035844111036115852096531936058301418300212090973660580⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_6_800 : bothSeg evalE (oGrid.idx 6) (oGrid.dm 6) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 6) oGrid.kl oGrid.kr 400 800 ⟨false,
  8123748762757352211559035844111036115852096531936058301418300212090973660580⟩ ⟨false, 0⟩ ⟨false,
  9279902317371248524730257325080019376091597927010808396958006939620888384496⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_6_1200 : bothSeg evalE (oGrid.idx 6) (oGrid.dm 6) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 6) oGrid.kl oGrid.kr 400 1200 ⟨false,
  9279902317371248524730257325080019376091597927010808396958006939620888384496⟩ ⟨false, 0⟩ ⟨false,
  9510363287569401803963615126365245487903126387327528164611630722559984276320⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_6_1600 : bothSeg evalE (oGrid.idx 6) (oGrid.dm 6) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 6) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9510363287569401803963615126365245487903126387327528164611630722559984276320⟩ ⟨false, 0⟩ ⟨false,
  9353662091089857427390846765916436690908189302375226010613958755853356074082⟩ ⟨false,
  159960820033684944420505819689499533664598136822051728798338347900838713610⟩ = true := by
  decide +kernel

theorem b_6_2000 : bothSeg evalE (oGrid.idx 6) (oGrid.dm 6) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 6) oGrid.kl oGrid.kr 400 2000 ⟨false,
  9353662091089857427390846765916436690908189302375226010613958755853356074082⟩ ⟨false,
  159960820033684944420505819689499533664598136822051728798338347900838713610⟩ ⟨false,
  9249329148163829185790896122978143378659017392287555090913791623570392541734⟩ ⟨false,
  264607377778473698753976208163101371289171947876059778424719836312005859310⟩ = true := by
  decide +kernel

theorem b_6_2400 : bothLoop evalE (oGrid.idx 6) (oGrid.dm 6) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 6) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  9249329148163829185790896122978143378659017392287555090913791623570392541734⟩ ⟨false,
  264607377778473698753976208163101371289171947876059778424719836312005859310⟩ = true := by
  decide +kernel

theorem o_row_6 : oGrid.row evalE 6 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_6_0).1 (outerLoop_of_seg (m := 1979) (bothSeg_sound
    b_6_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_6_800).1 (outerLoop_of_seg (m := 1179)
    (bothSeg_sound b_6_1200).1 (outerLoop_of_seg (m := 779) (bothSeg_sound b_6_1600).1
    (outerLoop_of_seg (m := 379) (bothSeg_sound b_6_2000).1 (bothLoop_sound b_6_2400).1))))))

theorem n_row_6 : nGrid.row evalE 6 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_6_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_6_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_6_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_6_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_6_1600).2 (negLoop_of_seg
    (m := 379) (bothSeg_sound b_6_2000).2 (bothLoop_sound b_6_2400).2))))))

theorem b_7_0 : bothSeg evalE (oGrid.idx 7) (oGrid.dm 7) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 7) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  5043153695041950907014032688165054818581005235617000717235392720828050350840⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_7_400 : bothSeg evalE (oGrid.idx 7) (oGrid.dm 7) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 7) oGrid.kl oGrid.kr 400 400 ⟨false,
  5043153695041950907014032688165054818581005235617000717235392720828050350840⟩ ⟨false, 0⟩ ⟨false,
  8096306799948425552654449787861679269944828270527201435393549697782465778546⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_7_800 : bothSeg evalE (oGrid.idx 7) (oGrid.dm 7) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 7) oGrid.kl oGrid.kr 400 800 ⟨false,
  8096306799948425552654449787861679269944828270527201435393549697782465778546⟩ ⟨false, 0⟩ ⟨false,
  9248747972451425746367624989211086522568110801044500639897453955556385090850⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_7_1200 : bothSeg evalE (oGrid.idx 7) (oGrid.dm 7) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 7) oGrid.kl oGrid.kr 400 1200 ⟨false,
  9248747972451425746367624989211086522568110801044500639897453955556385090850⟩ ⟨false, 0⟩ ⟨false,
  9478212759297934297939254239008170605192909203535085247651829818329386823190⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_7_1600 : bothSeg evalE (oGrid.idx 7) (oGrid.dm 7) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 7) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9478212759297934297939254239008170605192909203535085247651829818329386823190⟩ ⟨false, 0⟩ ⟨false,
  9321136593678282051659572838528119968109204545130835455335170659081561276104⟩ ⟨false,
  160271354645645524802376941750901044861654905412800403648871966470357509518⟩ = true := by
  decide +kernel

theorem b_7_2000 : bothSeg evalE (oGrid.idx 7) (oGrid.dm 7) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 7) oGrid.kl oGrid.kr 400 2000 ⟨false,
  9321136593678282051659572838528119968109204545130835455335170659081561276104⟩ ⟨false,
  160271354645645524802376941750901044861654905412800403648871966470357509518⟩ ⟨false,
  9217379738483317221717005326496743721033612817735447479212652658359775073368⟩ ⟨false,
  264349791870972585773945804987544063550981702804353081883104532703850180480⟩ = true := by
  decide +kernel

theorem b_7_2400 : bothLoop evalE (oGrid.idx 7) (oGrid.dm 7) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 7) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  9217379738483317221717005326496743721033612817735447479212652658359775073368⟩ ⟨false,
  264349791870972585773945804987544063550981702804353081883104532703850180480⟩ = true := by
  decide +kernel

theorem o_row_7 : oGrid.row evalE 7 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_7_0).1 (outerLoop_of_seg (m := 1979) (bothSeg_sound
    b_7_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_7_800).1 (outerLoop_of_seg (m := 1179)
    (bothSeg_sound b_7_1200).1 (outerLoop_of_seg (m := 779) (bothSeg_sound b_7_1600).1
    (outerLoop_of_seg (m := 379) (bothSeg_sound b_7_2000).1 (bothLoop_sound b_7_2400).1))))))

theorem n_row_7 : nGrid.row evalE 7 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_7_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_7_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_7_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_7_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_7_1600).2 (negLoop_of_seg
    (m := 379) (bothSeg_sound b_7_2000).2 (bothLoop_sound b_7_2400).2))))))

theorem b_8_0 : bothSeg evalE (oGrid.idx 8) (oGrid.dm 8) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 8) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  5025713409069440705249075620598056268176571992643126694186701840299136357438⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_8_400 : bothSeg evalE (oGrid.idx 8) (oGrid.dm 8) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 8) oGrid.kl oGrid.kr 400 400 ⟨false,
  5025713409069440705249075620598056268176571992643126694186701840299136357438⟩ ⟨false, 0⟩ ⟨false,
  8068938860793957931543163121768969174602267938608817415256800847725565936734⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_8_800 : bothSeg evalE (oGrid.idx 8) (oGrid.dm 8) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 8) oGrid.kl oGrid.kr 400 800 ⟨false,
  8068938860793957931543163121768969174602267938608817415256800847725565936734⟩ ⟨false, 0⟩ ⟨false,
  9217673737301784364587078910791675786396779645643179721460682697275367994748⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_8_1200 : bothSeg evalE (oGrid.idx 8) (oGrid.dm 8) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 8) oGrid.kl oGrid.kr 400 1200 ⟨false,
  9217673737301784364587078910791675786396779645643179721460682697275367994748⟩ ⟨false, 0⟩ ⟨false,
  9446143819162270011963903515554174194358152916645490894690363404949002600580⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_8_1600 : bothSeg evalE (oGrid.idx 8) (oGrid.dm 8) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 8) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9446143819162270011963903515554174194358152916645490894690363404949002600580⟩ ⟨false, 0⟩ ⟨false,
  9288695229392283712127362949167669965897147527429527964055807871310360267516⟩ ⟨false,
  160580038169933047920168791804655624174828430178538742463167601037334311218⟩ = true := by
  decide +kernel

theorem b_8_2000 : bothSeg evalE (oGrid.idx 8) (oGrid.dm 8) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 8) oGrid.kl oGrid.kr 400 2000 ⟨false,
  9288695229392283712127362949167669965897147527429527964055807871310360267516⟩ ⟨false,
  160580038169933047920168791804655624174828430178538742463167601037334311218⟩ ⟨false,
  9185512187505221535654078268101530690304685938892657033190920757649062949790⟩ ⟨false,
  264092687464907073272287445267973179332034222831010357048865273538979245054⟩ = true := by
  decide +kernel

theorem b_8_2400 : bothLoop evalE (oGrid.idx 8) (oGrid.dm 8) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 8) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  9185512187505221535654078268101530690304685938892657033190920757649062949790⟩ ⟨false,
  264092687464907073272287445267973179332034222831010357048865273538979245054⟩ = true := by
  decide +kernel

theorem o_row_8 : oGrid.row evalE 8 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_8_0).1 (outerLoop_of_seg (m := 1979) (bothSeg_sound
    b_8_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_8_800).1 (outerLoop_of_seg (m := 1179)
    (bothSeg_sound b_8_1200).1 (outerLoop_of_seg (m := 779) (bothSeg_sound b_8_1600).1
    (outerLoop_of_seg (m := 379) (bothSeg_sound b_8_2000).1 (bothLoop_sound b_8_2400).1))))))

theorem n_row_8 : nGrid.row evalE 8 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_8_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_8_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_8_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_8_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_8_1600).2 (negLoop_of_seg
    (m := 379) (bothSeg_sound b_8_2000).2 (bothLoop_sound b_8_2400).2))))))

theorem b_9_0 : bothSeg evalE (oGrid.idx 9) (oGrid.dm 9) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 9) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  5008324047382450914539641802155229179371896000315411642015514513414135819638⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_9_400 : bothSeg evalE (oGrid.idx 9) (oGrid.dm 9) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 9) oGrid.kl oGrid.kr 400 400 ⟨false,
  5008324047382450914539641802155229179371896000315411642015514513414135819638⟩ ⟨false, 0⟩ ⟨false,
  8041644899948489476891992887180472799348903237106869826648128746738490417604⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_9_800 : bothSeg evalE (oGrid.idx 9) (oGrid.dm 9) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 9) oGrid.kl oGrid.kr 400 800 ⟨false,
  8041644899948489476891992887180472799348903237106869826648128746738490417604⟩ ⟨false, 0⟩ ⟨false,
  9186679559054201806930653976170300312974714871027632768203618323201222806316⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_9_1200 : bothSeg evalE (oGrid.idx 9) (oGrid.dm 9) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 9) oGrid.kl oGrid.kr 400 1200 ⟨false,
  9186679559054201806930653976170300312974714871027632768203618323201222806316⟩ ⟨false, 0⟩ ⟨false,
  9414156419180084129145649255370180407432063167589574661660553199222908609664⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_9_1600 : bothSeg evalE (oGrid.idx 9) (oGrid.dm 9) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 9) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9414156419180084129145649255370180407432063167589574661660553199222908609664⟩ ⟨false, 0⟩ ⟨false,
  9256337911542212916981175668415857667400042528630932815258163923823942125076⟩ ⟨false,
  160887693888168154807147857639013475535491773377477922600857096069201632384⟩ = true := by
  decide +kernel

theorem b_9_2000 : bothSeg evalE (oGrid.idx 9) (oGrid.dm 9) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 9) oGrid.kl oGrid.kr 400 2000 ⟨false,
  9256337911542212916981175668415857667400042528630932815258163923823942125076⟩ ⟨false,
  160887693888168154807147857639013475535491773377477922600857096069201632384⟩ ⟨false,
  9153726394107351147208650425658037202870813826372264333901294834818181132596⟩ ⟨false,
  263836856400439806579712036708110069714266567469710124747494088566877463410⟩ = true := by
  decide +kernel

theorem b_9_2400 : bothLoop evalE (oGrid.idx 9) (oGrid.dm 9) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 9) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  9153726394107351147208650425658037202870813826372264333901294834818181132596⟩ ⟨false,
  263836856400439806579712036708110069714266567469710124747494088566877463410⟩ = true := by
  decide +kernel

theorem o_row_9 : oGrid.row evalE 9 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_9_0).1 (outerLoop_of_seg (m := 1979) (bothSeg_sound
    b_9_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_9_800).1 (outerLoop_of_seg (m := 1179)
    (bothSeg_sound b_9_1200).1 (outerLoop_of_seg (m := 779) (bothSeg_sound b_9_1600).1
    (outerLoop_of_seg (m := 379) (bothSeg_sound b_9_2000).1 (bothLoop_sound b_9_2400).1))))))

theorem n_row_9 : nGrid.row evalE 9 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_9_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_9_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_9_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_9_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_9_1600).2 (negLoop_of_seg
    (m := 379) (bothSeg_sound b_9_2000).2 (bothLoop_sound b_9_2400).2))))))

theorem b_10_0 : bothSeg evalE (oGrid.idx 10) (oGrid.dm 10) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 10) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4990985337897809120212749268421554094132928037095676461045140281746869847596⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_10_400 : bothSeg evalE (oGrid.idx 10) (oGrid.dm 10) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 10) oGrid.kl oGrid.kr 400 400 ⟨false,
  4990985337897809120212749268421554094132928037095676461045140281746869847596⟩ ⟨false, 0⟩ ⟨false,
  8014424591504530146153175928910472451739513909936011862125737233382896840968⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_10_800 : bothSeg evalE (oGrid.idx 10) (oGrid.dm 10) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 10) oGrid.kl oGrid.kr 400 800 ⟨false,
  8014424591504530146153175928910472451739513909936011862125737233382896840968⟩ ⟨false, 0⟩ ⟨false,
  9155765121900039777942358587711768762389856493469372768098631902945810610214⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_10_1200 : bothSeg evalE (oGrid.idx 10) (oGrid.dm 10) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 10) oGrid.kl oGrid.kr 400 1200 ⟨false,
  9155765121900039777942358587711768762389856493469372768098631902945810610214⟩ ⟨false, 0⟩ ⟨false,
  9382250242521295746133634408850655664622799239060296982906485043848639920244⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_10_1600 : bothSeg evalE (oGrid.idx 10) (oGrid.dm 10) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 10) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9382250242521295746133634408850655664622799239060296982906485043848639920244⟩ ⟨false, 0⟩ ⟨false,
  9224064404286257853218328446768622361073271614660489168599430062603122635048⟩ ⟨false,
  161192485951009291927092365129247320964612592720171723529730613696618732858⟩ = true := by
  decide +kernel

theorem b_10_2000 : bothSeg evalE (oGrid.idx 10) (oGrid.dm 10) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 10) oGrid.kl oGrid.kr 400 2000 ⟨false,
  9224064404286257853218328446768622361073271614660489168599430062603122635048⟩ ⟨false,
  161192485951009291927092365129247320964612592720171723529730613696618732858⟩ ⟨false,
  9122022137723878766925646656783034322416733413786181978339058653779835686560⟩ ⟨false,
  263580514578403664552903484691611124453292689737753160917335027094088405308⟩ = true := by
  decide +kernel

theorem b_10_2400 : bothLoop evalE (oGrid.idx 10) (oGrid.dm 10) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 10) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  9122022137723878766925646656783034322416733413786181978339058653779835686560⟩ ⟨false,
  263580514578403664552903484691611124453292689737753160917335027094088405308⟩ = true := by
  decide +kernel

theorem o_row_10 : oGrid.row evalE 10 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_10_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_10_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_10_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_10_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_10_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_10_2000).1
    (bothLoop_sound b_10_2400).1))))))

theorem n_row_10 : nGrid.row evalE 10 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_10_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_10_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_10_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_10_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_10_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_10_2000).2 (bothLoop_sound b_10_2400).2))))))

theorem b_11_0 : bothSeg evalE (oGrid.idx 11) (oGrid.dm 11) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 11) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4973697257197534113040520856485103978898749445939567180177766570825081883808⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_11_400 : bothSeg evalE (oGrid.idx 11) (oGrid.dm 11) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 11) oGrid.kl oGrid.kr 400 400 ⟨false,
  4973697257197534113040520856485103978898749445939567180177766570825081883808⟩ ⟨false, 0⟩ ⟨false,
  7987277876670038413268149687463810540547454360199418175166940149710732244396⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_11_800 : bothSeg evalE (oGrid.idx 11) (oGrid.dm 11) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 11) oGrid.kl oGrid.kr 400 800 ⟨false,
  7987277876670038413268149687463810540547454360199418175166940149710732244396⟩ ⟨false, 0⟩ ⟨false,
  9124930373913222495739752022128991285478523132415258157620663538707088074796⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_11_1200 : bothSeg evalE (oGrid.idx 11) (oGrid.dm 11) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 11) oGrid.kl oGrid.kr 400 1200 ⟨false,
  9124930373913222495739752022128991285478523132415258157620663538707088074796⟩ ⟨false, 0⟩ ⟨false,
  9350425257210690221716990826487426822379733690812105503369535775558263042730⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_11_1600 : bothSeg evalE (oGrid.idx 11) (oGrid.dm 11) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 11) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9350425257210690221716990826487426822379733690812105503369535775558263042730⟩ ⟨false, 0⟩ ⟨false,
  9191874600625739298410594143292416021638045859053418704321662788332589221694⟩ ⟨false,
  161495625996800987230715183615009984786311541121570006890798176020099459900⟩ = true := by
  decide +kernel

theorem b_11_2000 : bothSeg evalE (oGrid.idx 11) (oGrid.dm 11) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 11) oGrid.kl oGrid.kr 400 2000 ⟨false,
  9191874600625739298410594143292416021638045859053418704321662788332589221694⟩ ⟨false,
  161495625996800987230715183615009984786311541121570006890798176020099459900⟩ ⟨false,
  9090399261955753094417445639877670826216122043557725540810237634303287728912⟩ ⟨false,
  263324817991536385897127386068752941908409566619774239094657814340089233032⟩ = true := by
  decide +kernel

theorem b_11_2400 : bothLoop evalE (oGrid.idx 11) (oGrid.dm 11) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 11) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  9090399261955753094417445639877670826216122043557725540810237634303287728912⟩ ⟨false,
  263324817991536385897127386068752941908409566619774239094657814340089233032⟩ = true := by
  decide +kernel

theorem o_row_11 : oGrid.row evalE 11 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_11_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_11_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_11_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_11_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_11_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_11_2000).1
    (bothLoop_sound b_11_2400).1))))))

theorem n_row_11 : nGrid.row evalE 11 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_11_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_11_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_11_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_11_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_11_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_11_2000).2 (bothLoop_sound b_11_2400).2))))))

end SandierSerfaty.CertData.Box
