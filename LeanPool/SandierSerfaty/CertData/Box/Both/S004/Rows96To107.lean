/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 96–107

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_96_0 : bothSeg evalE (oGrid.idx 96) (oGrid.dm 96) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 96) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3675079270275636792641321870479287099994993858552391224576767073496038170470⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_96_400 : bothSeg evalE (oGrid.idx 96) (oGrid.dm 96) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 96) oGrid.kl oGrid.kr 400 400 ⟨false,
  3675079270275636792641321870479287099994993858552391224576767073496038170470⟩ ⟨false, 0⟩ ⟨false,
  5931203528458140884692653934192592672999106646230377313285597217315109271802⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_96_800 : bothSeg evalE (oGrid.idx 96) (oGrid.dm 96) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 96) oGrid.kl oGrid.kr 400 800 ⟨false,
  5931203528458140884692653934192592672999106646230377313285597217315109271802⟩ ⟨false, 0⟩ ⟨false,
  6778197815513688598433752727110211192312998037414119370296816389107058697644⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_96_1200 : bothSeg evalE (oGrid.idx 96) (oGrid.dm 96) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 96) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6778197815513688598433752727110211192312998037414119370296816389107058697644⟩ ⟨false, 0⟩ ⟨false,
  6925186798576233765446718649371572503711400179751583959033918928251291991744⟩ ⟨false,
  79958219954343744221014931135792283689039808433893165119777023990251522⟩ = true := by
  decide +kernel

theorem b_96_1600 : bothSeg evalE (oGrid.idx 96) (oGrid.dm 96) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 96) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6925186798576233765446718649371572503711400179751583959033918928251291991744⟩ ⟨false,
  79958219954343744221014931135792283689039808433893165119777023990251522⟩ ⟨false,
  6744481027767884367214359768798945742418916987598988327352070258405842268936⟩ ⟨false,
  181038666364203946362781998549836199601100737324658174468671141196736025574⟩ = true := by
  decide +kernel

theorem b_96_2000 : bothSeg evalE (oGrid.idx 96) (oGrid.dm 96) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 96) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6744481027767884367214359768798945742418916987598988327352070258405842268936⟩ ⟨false,
  181038666364203946362781998549836199601100737324658174468671141196736025574⟩ ⟨false,
  6682810122249970172373824002297341521039579196168440671664307327520396897486⟩ ⟨false,
  243404634132045680032501287203173718644387070374901612155837331134232862570⟩ = true := by
  decide +kernel

theorem b_96_2400 : bothLoop evalE (oGrid.idx 96) (oGrid.dm 96) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 96) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6682810122249970172373824002297341521039579196168440671664307327520396897486⟩ ⟨false,
  243404634132045680032501287203173718644387070374901612155837331134232862570⟩ = true := by
  decide +kernel

theorem o_row_96 : oGrid.row evalE 96 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_96_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_96_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_96_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_96_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_96_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_96_2000).1
    (bothLoop_sound b_96_2400).1))))))

theorem n_row_96 : nGrid.row evalE 96 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_96_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_96_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_96_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_96_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_96_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_96_2000).2 (bothLoop_sound b_96_2400).2))))))

theorem b_97_0 : bothSeg evalE (oGrid.idx 97) (oGrid.dm 97) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 97) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3661657474609464641178783006073734520373378576751961275624640896167150746458⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_97_400 : bothSeg evalE (oGrid.idx 97) (oGrid.dm 97) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 97) oGrid.kl oGrid.kr 400 400 ⟨false,
  3661657474609464641178783006073734520373378576751961275624640896167150746458⟩ ⟨false, 0⟩ ⟨false,
  5909777334374115377302535412339411598760195949157931702755722902792444243296⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_97_800 : bothSeg evalE (oGrid.idx 97) (oGrid.dm 97) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 97) oGrid.kl oGrid.kr 400 800 ⟨false,
  5909777334374115377302535412339411598760195949157931702755722902792444243296⟩ ⟨false, 0⟩ ⟨false,
  6753625149388024341330750316353394277901166285340415747891801907052207926454⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_97_1200 : bothSeg evalE (oGrid.idx 97) (oGrid.dm 97) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 97) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6753625149388024341330750316353394277901166285340415747891801907052207926454⟩ ⟨false, 0⟩ ⟨false,
  6899739431720768328828875541113202867834748085723093447356655855939537081296⟩ ⟨false,
  101959106463270538168943856422870528729150576274105198696457106605831276⟩ = true := by
  decide +kernel

theorem b_97_1600 : bothSeg evalE (oGrid.idx 97) (oGrid.dm 97) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 97) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6899739431720768328828875541113202867834748085723093447356655855939537081296⟩ ⟨false,
  101959106463270538168943856422870528729150576274105198696457106605831276⟩ ⟨false,
  6718892459705190052616000867664845665576796018844398185648265279301647233418⟩ ⟨false,
  181202678778398353354798661880496796125113174750649399343854064840916421328⟩ = true := by
  decide +kernel

theorem b_97_2000 : bothSeg evalE (oGrid.idx 97) (oGrid.dm 97) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 97) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6718892459705190052616000867664845665576796018844398185648265279301647233418⟩ ⟨false,
  181202678778398353354798661880496796125113174750649399343854064840916421328⟩ ⟨false,
  6657589758580085170464480347475848468309127484435104755772125594802173095224⟩ ⟨false,
  243202037879252176668019018402987990005870005803278112519696468814363132830⟩ = true := by
  decide +kernel

theorem b_97_2400 : bothLoop evalE (oGrid.idx 97) (oGrid.dm 97) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 97) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6657589758580085170464480347475848468309127484435104755772125594802173095224⟩ ⟨false,
  243202037879252176668019018402987990005870005803278112519696468814363132830⟩ = true := by
  decide +kernel

theorem o_row_97 : oGrid.row evalE 97 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_97_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_97_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_97_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_97_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_97_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_97_2000).1
    (bothLoop_sound b_97_2400).1))))))

theorem n_row_97 : nGrid.row evalE 97 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_97_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_97_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_97_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_97_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_97_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_97_2000).2 (bothLoop_sound b_97_2400).2))))))

theorem b_98_0 : bothSeg evalE (oGrid.idx 98) (oGrid.dm 98) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 98) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3648275458417715931952781965827226061304351397732665133101689506674967934226⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_98_400 : bothSeg evalE (oGrid.idx 98) (oGrid.dm 98) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 98) oGrid.kl oGrid.kr 400 400 ⟨false,
  3648275458417715931952781965827226061304351397732665133101689506674967934226⟩ ⟨false, 0⟩ ⟨false,
  5888411090731987946348370277948538795301805109865172653180704519215338632868⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_98_800 : bothSeg evalE (oGrid.idx 98) (oGrid.dm 98) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 98) oGrid.kl oGrid.kr 400 800 ⟨false,
  5888411090731987946348370277948538795301805109865172653180704519215338632868⟩ ⟨false, 0⟩ ⟨false,
  6729118818277862719145495682695052830623644385517852785742452741727392546326⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_98_1200 : bothSeg evalE (oGrid.idx 98) (oGrid.dm 98) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 98) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6729118818277862719145495682695052830623644385517852785742452741727392546326⟩ ⟨false, 0⟩ ⟨false,
  6874357844945769209684212485575552790814452060116364875005984900019783634150⟩ ⟨false,
  126909638733984094040380254367470086741790026353303480255530681534753382⟩ = true := by
  decide +kernel

theorem b_98_1600 : bothSeg evalE (oGrid.idx 98) (oGrid.dm 98) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 98) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6874357844945769209684212485575552790814452060116364875005984900019783634150⟩ ⟨false,
  126909638733984094040380254367470086741790026353303480255530681534753382⟩ ⟨false,
  6693374254969854083170226845871174071954390214152926845309705974255079709414⟩ ⟨false,
  181364879435415436403014474998477764485684453661680961115483310097816274482⟩ = true := by
  decide +kernel

theorem b_98_2000 : bothSeg evalE (oGrid.idx 98) (oGrid.dm 98) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 98) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6693374254969854083170226845871174071954390214152926845309705974255079709414⟩ ⟨false,
  181364879435415436403014474998477764485684453661680961115483310097816274482⟩ ⟨false,
  6632437461369037555796777401109748886361919047821663437226945247241467776554⟩ ⟨false,
  242999696451988688506828367311572544702413713258054058758666590285707605386⟩ = true := by
  decide +kernel

theorem b_98_2400 : bothLoop evalE (oGrid.idx 98) (oGrid.dm 98) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 98) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6632437461369037555796777401109748886361919047821663437226945247241467776554⟩ ⟨false,
  242999696451988688506828367311572544702413713258054058758666590285707605386⟩ = true := by
  decide +kernel

theorem o_row_98 : oGrid.row evalE 98 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_98_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_98_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_98_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_98_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_98_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_98_2000).1
    (bothLoop_sound b_98_2400).1))))))

theorem n_row_98 : nGrid.row evalE 98 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_98_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_98_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_98_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_98_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_98_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_98_2000).2 (bothLoop_sound b_98_2400).2))))))

theorem b_99_0 : bothSeg evalE (oGrid.idx 99) (oGrid.dm 99) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 99) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3634933129476895360274082780765830288770885240041591611171229228305450635682⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_99_400 : bothSeg evalE (oGrid.idx 99) (oGrid.dm 99) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 99) oGrid.kl oGrid.kr 400 400 ⟨false,
  3634933129476895360274082780765830288770885240041591611171229228305450635682⟩ ⟨false, 0⟩ ⟨false,
  5867104629347428646545168951038231526272133560496777169428141139610631135388⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_99_800 : bothSeg evalE (oGrid.idx 99) (oGrid.dm 99) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 99) oGrid.kl oGrid.kr 400 800 ⟨false,
  5867104629347428646545168951038231526272133560496777169428141139610631135388⟩ ⟨false, 0⟩ ⟨false,
  6704678670386705156386841054610637313189462071938084778064089564019407496076⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_99_1200 : bothSeg evalE (oGrid.idx 99) (oGrid.dm 99) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 99) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6704678670386705156386841054610637313189462071938084778064089564019407496076⟩ ⟨false, 0⟩ ⟨false,
  6849041719424962849100770581149603648011097153838801475808368724275806072774⟩ ⟨false,
  155002025101997778094613173941814285980090342392207779811024339717621856⟩ = true := by
  decide +kernel

theorem b_99_1600 : bothSeg evalE (oGrid.idx 99) (oGrid.dm 99) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 99) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6849041719424962849100770581149603648011097153838801475808368724275806072774⟩ ⟨false,
  155002025101997778094613173941814285980090342392207779811024339717621856⟩ ⟨false,
  6667926027277403347394373001423109696241204209307704679869293635080854393080⟩ ⟨false,
  181525682740807545635130702020547684375524879321928187870482444248172000964⟩ = true := by
  decide +kernel

theorem b_99_2000 : bothSeg evalE (oGrid.idx 99) (oGrid.dm 99) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 99) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6667926027277403347394373001423109696241204209307704679869293635080854393080⟩ ⟨false,
  181525682740807545635130702020547684375524879321928187870482444248172000964⟩ ⟨false,
  6607352860988642703555999261730571741588651562878869089455393815695525119454⟩ ⟨false,
  242798499037644507537938952379667150647434252822011275643311757899468233628⟩ = true := by
  decide +kernel

theorem b_99_2400 : bothLoop evalE (oGrid.idx 99) (oGrid.dm 99) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 99) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6607352860988642703555999261730571741588651562878869089455393815695525119454⟩ ⟨false,
  242798499037644507537938952379667150647434252822011275643311757899468233628⟩ = true := by
  decide +kernel

theorem o_row_99 : oGrid.row evalE 99 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_99_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_99_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_99_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_99_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_99_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_99_2000).1
    (bothLoop_sound b_99_2400).1))))))

theorem n_row_99 : nGrid.row evalE 99 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_99_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_99_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_99_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_99_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_99_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_99_2000).2 (bothLoop_sound b_99_2400).2))))))

theorem b_100_0 : bothSeg evalE (oGrid.idx 100) (oGrid.dm 100) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 100) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3621630428098647450513590830338908457002396195229446692635795412349227999580⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_100_400 : bothSeg evalE (oGrid.idx 100) (oGrid.dm 100) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 100) oGrid.kl oGrid.kr 400 400 ⟨false,
  3621630428098647450513590830338908457002396195229446692635795412349227999580⟩ ⟨false, 0⟩ ⟨false,
  5845857861954942761395111523674211811282814357030101882676332734890304216416⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_100_800 : bothSeg evalE (oGrid.idx 100) (oGrid.dm 100) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 100) oGrid.kl oGrid.kr 400 800 ⟨false,
  5845857861954942761395111523674211811282814357030101882676332734890304216416⟩ ⟨false, 0⟩ ⟨false,
  6680304685620912477432897047221176688486791196385558596168574932098017502440⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_100_1200 : bothSeg evalE (oGrid.idx 100) (oGrid.dm 100) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 100) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6680304685620912477432897047221176688486791196385558596168574932098017502440⟩ ⟨false, 0⟩ ⟨false,
  6823790966844931218374386350294424027966771269458426367725541365487288833860⟩ ⟨false,
  186406579622777328166326106318896104763793365303329660192404464643800806⟩ = true := by
  decide +kernel

theorem b_100_1600 : bothSeg evalE (oGrid.idx 100) (oGrid.dm 100) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 100) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6823790966844931218374386350294424027966771269458426367725541365487288833860⟩ ⟨false,
  186406579622777328166326106318896104763793365303329660192404464643800806⟩ ⟨false,
  6642547848140040752849357459397414839076005212882655222948642677695839376926⟩ ⟨false,
  181685205064342366723614157225435170466212742258739341606045872228194212530⟩ = true := by
  decide +kernel

theorem b_100_2000 : bothSeg evalE (oGrid.idx 100) (oGrid.dm 100) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 100) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6642547848140040752849357459397414839076005212882655222948642677695839376926⟩ ⟨false,
  181685205064342366723614157225435170466212742258739341606045872228194212530⟩ ⟨false,
  6582336028432856940422113119643311201221038113149376441297232087752636279606⟩ ⟨false,
  242598039690397906300568301423244333356690809394242374382097500596462082364⟩ = true := by
  decide +kernel

theorem b_100_2400 : bothLoop evalE (oGrid.idx 100) (oGrid.dm 100) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 100) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6582336028432856940422113119643311201221038113149376441297232087752636279606⟩ ⟨false,
  242598039690397906300568301423244333356690809394242374382097500596462082364⟩ = true := by
  decide +kernel

theorem o_row_100 : oGrid.row evalE 100 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_100_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_100_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_100_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_100_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_100_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_100_2000).1
    (bothLoop_sound b_100_2400).1))))))

theorem n_row_100 : nGrid.row evalE 100 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_100_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_100_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_100_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_100_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_100_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_100_2000).2 (bothLoop_sound b_100_2400).2))))))

theorem b_101_0 : bothSeg evalE (oGrid.idx 101) (oGrid.dm 101) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 101) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3608367222650977707031448279696330353036870866789205879712705025192532624826⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_101_400 : bothSeg evalE (oGrid.idx 101) (oGrid.dm 101) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 101) oGrid.kl oGrid.kr 400 400 ⟨false,
  3608367222650977707031448279696330353036870866789205879712705025192532624826⟩ ⟨false, 0⟩ ⟨false,
  5824670627223133690740162469655912092523834847131786436262933980568773654008⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_101_800 : bothSeg evalE (oGrid.idx 101) (oGrid.dm 101) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 101) oGrid.kl oGrid.kr 400 800 ⟨false,
  5824670627223133690740162469655912092523834847131786436262933980568773654008⟩ ⟨false, 0⟩ ⟨false,
  6655996605070329709551690092409518560658885753312355641458349787874652645456⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_101_1200 : bothSeg evalE (oGrid.idx 101) (oGrid.dm 101) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 101) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6655996605070329709551690092409518560658885753312355641458349787874652645456⟩ ⟨false, 0⟩ ⟨false,
  6798605160103012371296669237421646031817191658379691354126534691807282362932⟩ ⟨false,
  221513463555598531731095764172276547774595171671283019119930837739787546⟩ = true := by
  decide +kernel

theorem b_101_1600 : bothSeg evalE (oGrid.idx 101) (oGrid.dm 101) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 101) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6798605160103012371296669237421646031817191658379691354126534691807282362932⟩ ⟨false,
  221513463555598531731095764172276547774595171671283019119930837739787546⟩ ⟨false,
  6617239407554171149788448382740720704639993553276431733318377872074640383110⟩ ⟨false,
  181843589417889150282979464430070877725919400288701487761517487294299936396⟩ = true := by
  decide +kernel

theorem b_101_2000 : bothSeg evalE (oGrid.idx 101) (oGrid.dm 101) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 101) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6617239407554171149788448382740720704639993553276431733318377872074640383110⟩ ⟨false,
  181843589417889150282979464430070877725919400288701487761517487294299936396⟩ ⟨false,
  6557386656293466944181998549136953077017005451492642189262870466051835366386⟩ ⟨false,
  242398971618871104004620327437204949109597781174799797955285715934639313544⟩ = true := by
  decide +kernel

theorem b_101_2400 : bothLoop evalE (oGrid.idx 101) (oGrid.dm 101) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 101) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6557386656293466944181998549136953077017005451492642189262870466051835366386⟩ ⟨false,
  242398971618871104004620327437204949109597781174799797955285715934639313544⟩ = true := by
  decide +kernel

theorem o_row_101 : oGrid.row evalE 101 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_101_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_101_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_101_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_101_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_101_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_101_2000).1
    (bothLoop_sound b_101_2400).1))))))

theorem n_row_101 : nGrid.row evalE 101 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_101_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_101_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_101_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_101_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_101_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_101_2000).2 (bothLoop_sound b_101_2400).2))))))

theorem b_102_0 : bothSeg evalE (oGrid.idx 102) (oGrid.dm 102) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 102) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3595143430452926692615880204637797367541994165153350485662912017299266522252⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_102_400 : bothSeg evalE (oGrid.idx 102) (oGrid.dm 102) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 102) oGrid.kl oGrid.kr 400 400 ⟨false,
  3595143430452926692615880204637797367541994165153350485662912017299266522252⟩ ⟨false, 0⟩ ⟨false,
  5803542859627959490611620535167229961718435483020676231923918826790743335110⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_102_800 : bothSeg evalE (oGrid.idx 102) (oGrid.dm 102) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 102) oGrid.kl oGrid.kr 400 800 ⟨false,
  5803542859627959490611620535167229961718435483020676231923918826790743335110⟩ ⟨false, 0⟩ ⟨false,
  6631754400973059452800258833518858856940457146328934797789830717315846952556⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_102_1200 : bothSeg evalE (oGrid.idx 102) (oGrid.dm 102) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 102) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6631754400973059452800258833518858856940457146328934797789830717315846952556⟩ ⟨false, 0⟩ ⟨false,
  6773484170104382898924407356309435323324886382834513315999106444794211498836⟩ ⟨false,
  260051586182255107903022441080280576715919243280582777890210735608048296⟩ = true := by
  decide +kernel

theorem b_102_1600 : bothSeg evalE (oGrid.idx 102) (oGrid.dm 102) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 102) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6773484170104382898924407356309435323324886382834513315999106444794211498836⟩ ⟨false,
  260051586182255107903022441080280576715919243280582777890210735608048296⟩ ⟨false,
  6592000635553710979568190683391867915380557637530341586081046321616327011934⟩ ⟨false,
  182000811984933277809007459968694146759028147363563311999813654821136901650⟩ = true := by
  decide +kernel

theorem b_102_2000 : bothSeg evalE (oGrid.idx 102) (oGrid.dm 102) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 102) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6592000635553710979568190683391867915380557637530341586081046321616327011934⟩ ⟨false,
  182000811984933277809007459968694146759028147363563311999813654821136901650⟩ ⟨false,
  6532504694403115987579527074037862267412541338170948693227270922733236993504⟩ ⟨false,
  242200793578981094632353445595455133542261463545354337213791480003744557472⟩ = true := by
  decide +kernel

theorem b_102_2400 : bothLoop evalE (oGrid.idx 102) (oGrid.dm 102) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 102) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6532504694403115987579527074037862267412541338170948693227270922733236993504⟩ ⟨false,
  242200793578981094632353445595455133542261463545354337213791480003744557472⟩ = true := by
  decide +kernel

theorem o_row_102 : oGrid.row evalE 102 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_102_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_102_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_102_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_102_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_102_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_102_2000).1
    (bothLoop_sound b_102_2400).1))))))

theorem n_row_102 : nGrid.row evalE 102 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_102_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_102_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_102_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_102_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_102_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_102_2000).2 (bothLoop_sound b_102_2400).2))))))

theorem b_103_0 : bothSeg evalE (oGrid.idx 103) (oGrid.dm 103) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 103) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3581958940235624973101152875171766180549982620967843983369271527200949745606⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_103_400 : bothSeg evalE (oGrid.idx 103) (oGrid.dm 103) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 103) oGrid.kl oGrid.kr 400 400 ⟨false,
  3581958940235624973101152875171766180549982620967843983369271527200949745606⟩ ⟨false, 0⟩ ⟨false,
  5782474348076934158312547926728951623065323447451878077055576578807935062146⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_103_800 : bothSeg evalE (oGrid.idx 103) (oGrid.dm 103) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 103) oGrid.kl oGrid.kr 400 800 ⟨false,
  5782474348076934158312547926728951623065323447451878077055576578807935062146⟩ ⟨false, 0⟩ ⟨false,
  6607577911805819486414070600260713704795411326559135547252325960654968837680⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_103_1200 : bothSeg evalE (oGrid.idx 103) (oGrid.dm 103) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 103) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6607577911805819486414070600260713704795411326559135547252325960654968837680⟩ ⟨false, 0⟩ ⟨false,
  6748427714385119758902706193647614178127406684994242184017807489495385232542⟩ ⟨false,
  302194603646781119508238188277941767907852196517738879673865008283788898⟩ = true := by
  decide +kernel

theorem b_103_1600 : bothSeg evalE (oGrid.idx 103) (oGrid.dm 103) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 103) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6748427714385119758902706193647614178127406684994242184017807489495385232542⟩ ⟨false,
  302194603646781119508238188277941767907852196517738879673865008283788898⟩ ⟨false,
  6566831454796978268077643039324710155130630349283095006169697009846644289014⟩ ⟨false,
  182156258080746229964943156898017033498376452928783230938060698060177303110⟩ = true := by
  decide +kernel

theorem b_103_2000 : bothSeg evalE (oGrid.idx 103) (oGrid.dm 103) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 103) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6566831454796978268077643039324710155130630349283095006169697009846644289014⟩ ⟨false,
  182156258080746229964943156898017033498376452928783230938060698060177303110⟩ ⟨false,
  6507690064096638884803531605997356075473562323808698843040122442980136720322⟩ ⟨false,
  242003250193395842891203846006615536735383455950656971689983789067829555680⟩ = true := by
  decide +kernel

theorem b_103_2400 : bothLoop evalE (oGrid.idx 103) (oGrid.dm 103) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 103) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6507690064096638884803531605997356075473562323808698843040122442980136720322⟩ ⟨false,
  242003250193395842891203846006615536735383455950656971689983789067829555680⟩ = true := by
  decide +kernel

theorem o_row_103 : oGrid.row evalE 103 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_103_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_103_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_103_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_103_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_103_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_103_2000).1
    (bothLoop_sound b_103_2400).1))))))

theorem n_row_103 : nGrid.row evalE 103 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_103_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_103_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_103_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_103_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_103_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_103_2000).2 (bothLoop_sound b_103_2400).2))))))

theorem b_104_0 : bothSeg evalE (oGrid.idx 104) (oGrid.dm 104) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 104) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3568813587624648304725314697448193845878844386902472540916122520155659630356⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_104_400 : bothSeg evalE (oGrid.idx 104) (oGrid.dm 104) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 104) oGrid.kl oGrid.kr 400 400 ⟨false,
  3568813587624648304725314697448193845878844386902472540916122520155659630356⟩ ⟨false, 0⟩ ⟨false,
  5761464956788918808145295191833945724957480980897828968602937569216520196046⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_104_800 : bothSeg evalE (oGrid.idx 104) (oGrid.dm 104) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 104) oGrid.kl oGrid.kr 400 800 ⟨false,
  5761464956788918808145295191833945724957480980897828968602937569216520196046⟩ ⟨false, 0⟩ ⟨false,
  6583466929700582167065991303031717162104142138710867892637899707775580679510⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_104_1200 : bothSeg evalE (oGrid.idx 104) (oGrid.dm 104) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 104) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6583466929700582167065991303031717162104142138710867892637899707775580679510⟩ ⟨false, 0⟩ ⟨false,
  6723435464668090017385733843975211895915426972356728578599910431059015033952⟩ ⟨false,
  348085987959851031661568218627509814734482843547432642762701194391725774⟩ = true := by
  decide +kernel

theorem b_104_1600 : bothSeg evalE (oGrid.idx 104) (oGrid.dm 104) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 104) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6723435464668090017385733843975211895915426972356728578599910431059015033952⟩ ⟨false,
  348085987959851031661568218627509814734482843547432642762701194391725774⟩ ⟨false,
  6541731637932575775064264623253538894084906203909095070928005106964688391674⟩ ⟨false,
  182310155582623260198325157661705036812933107971040628585347797392894145742⟩ = true := by
  decide +kernel

theorem b_104_2000 : bothSeg evalE (oGrid.idx 104) (oGrid.dm 104) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 104) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6541731637932575775064264623253538894084906203909095070928005106964688391674⟩ ⟨false,
  182310155582623260198325157661705036812933107971040628585347797392894145742⟩ ⟨false,
  6482942553066325162556762793182909780909394673781327560529781053691152301712⟩ ⟨false,
  241806338199229798137859645827602971781584563117923232861402832636338965212⟩ = true := by
  decide +kernel

theorem b_104_2400 : bothLoop evalE (oGrid.idx 104) (oGrid.dm 104) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 104) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6482942553066325162556762793182909780909394673781327560529781053691152301712⟩ ⟨false,
  241806338199229798137859645827602971781584563117923232861402832636338965212⟩ = true := by
  decide +kernel

theorem o_row_104 : oGrid.row evalE 104 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_104_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_104_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_104_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_104_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_104_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_104_2000).1
    (bothLoop_sound b_104_2400).1))))))

theorem n_row_104 : nGrid.row evalE 104 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_104_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_104_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_104_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_104_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_104_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_104_2000).2 (bothLoop_sound b_104_2400).2))))))

theorem b_105_0 : bothSeg evalE (oGrid.idx 105) (oGrid.dm 105) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 105) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3555707306792094696499866769596395902960624555451207239761307379477237446962⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_105_400 : bothSeg evalE (oGrid.idx 105) (oGrid.dm 105) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 105) oGrid.kl oGrid.kr 400 400 ⟨false,
  3555707306792094696499866769596395902960624555451207239761307379477237446962⟩ ⟨false, 0⟩ ⟨false,
  5740514536972995850085414345282300088247107519957111029935712790499006257840⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_105_800 : bothSeg evalE (oGrid.idx 105) (oGrid.dm 105) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 105) oGrid.kl oGrid.kr 400 800 ⟨false,
  5740514536972995850085414345282300088247107519957111029935712790499006257840⟩ ⟨false, 0⟩ ⟨false,
  6559421326972229208483122538721670624826391075865507605204647000759591612322⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_105_1200 : bothSeg evalE (oGrid.idx 105) (oGrid.dm 105) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 105) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6559421326972229208483122538721670624826391075865507605204647000759591612322⟩ ⟨false, 0⟩ ⟨false,
  6698507203747531439529811420307701861590306507158074397302482438124115332316⟩ ⟨false,
  397792003239117846278525436661095132046606056077289508749097456860867240⟩ = true := by
  decide +kernel

theorem b_105_1600 : bothSeg evalE (oGrid.idx 105) (oGrid.dm 105) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 105) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6698507203747531439529811420307701861590306507158074397302482438124115332316⟩ ⟨false,
  397792003239117846278525436661095132046606056077289508749097456860867240⟩ ⟨false,
  6516700955907019937375179122465186729758288923518459226461126823111108265534⟩ ⟨false,
  182462866830705848021622169951192267247724742160520154241479578706306108610⟩ = true := by
  decide +kernel

theorem b_105_2000 : bothSeg evalE (oGrid.idx 105) (oGrid.dm 105) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 105) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6516700955907019937375179122465186729758288923518459226461126823111108265534⟩ ⟨false,
  182462866830705848021622169951192267247724742160520154241479578706306108610⟩ ⟨false,
  6458261936108710424042004739773599116189259193063293990574249988800181097170⟩ ⟨false,
  241610445735988294038447273523531753861184820062025713794721685507449578434⟩ = true := by
  decide +kernel

theorem b_105_2400 : bothLoop evalE (oGrid.idx 105) (oGrid.dm 105) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 105) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6458261936108710424042004739773599116189259193063293990574249988800181097170⟩ ⟨false,
  241610445735988294038447273523531753861184820062025713794721685507449578434⟩ = true := by
  decide +kernel

theorem o_row_105 : oGrid.row evalE 105 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_105_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_105_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_105_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_105_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_105_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_105_2000).1
    (bothLoop_sound b_105_2400).1))))))

theorem n_row_105 : nGrid.row evalE 105 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_105_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_105_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_105_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_105_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_105_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_105_2000).2 (bothLoop_sound b_105_2400).2))))))

theorem b_106_0 : bothSeg evalE (oGrid.idx 106) (oGrid.dm 106) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 106) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3542639982431569591725272581031837630461681755200925612820476836807408050394⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_106_400 : bothSeg evalE (oGrid.idx 106) (oGrid.dm 106) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 106) oGrid.kl oGrid.kr 400 400 ⟨false,
  3542639982431569591725272581031837630461681755200925612820476836807408050394⟩ ⟨false, 0⟩ ⟨false,
  5719622933028204878509263959788851912244605804199113204951019687453941760230⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_106_800 : bothSeg evalE (oGrid.idx 106) (oGrid.dm 106) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 106) oGrid.kl oGrid.kr 400 800 ⟨false,
  5719622933028204878509263959788851912244605804199113204951019687453941760230⟩ ⟨false, 0⟩ ⟨false,
  6535441001246576882711492233198076786548145469314404317431537017330656955380⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_106_1200 : bothSeg evalE (oGrid.idx 106) (oGrid.dm 106) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 106) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6535441001246576882711492233198076786548145469314404317431537017330656955380⟩ ⟨false, 0⟩ ⟨false,
  6673642674135691031629948226590298244882767679144310345079061574131758251194⟩ ⟨false,
  451465579122157791744712507990499999878363726990872057357342622805960902⟩ = true := by
  decide +kernel

theorem b_106_1600 : bothSeg evalE (oGrid.idx 106) (oGrid.dm 106) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 106) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6673642674135691031629948226590298244882767679144310345079061574131758251194⟩ ⟨false,
  451465579122157791744712507990499999878363726990872057357342622805960902⟩ ⟨false,
  6491739440453412685581736620958626069895005304289119627483824406174692713986⟩ ⟨false,
  182614591097925180860974173015074451610243046904064945330931406264629427206⟩ = true := by
  decide +kernel

theorem b_106_2000 : bothSeg evalE (oGrid.idx 106) (oGrid.dm 106) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 106) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6491739440453412685581736620958626069895005304289119627483824406174692713986⟩ ⟨false,
  182614591097925180860974173015074451610243046904064945330931406264629427206⟩ ⟨false,
  6433648261679372943571764587151252298448163294373151524730928957180367067158⟩ ⟨false,
  241415913799746001478718723935034919592330861708650887754873150624842205976⟩ = true := by
  decide +kernel

theorem b_106_2400 : bothLoop evalE (oGrid.idx 106) (oGrid.dm 106) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 106) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6433648261679372943571764587151252298448163294373151524730928957180367067158⟩ ⟨false,
  241415913799746001478718723935034919592330861708650887754873150624842205976⟩ = true := by
  decide +kernel

theorem o_row_106 : oGrid.row evalE 106 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_106_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_106_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_106_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_106_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_106_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_106_2000).1
    (bothLoop_sound b_106_2400).1))))))

theorem n_row_106 : nGrid.row evalE 106 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_106_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_106_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_106_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_106_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_106_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_106_2000).2 (bothLoop_sound b_106_2400).2))))))

theorem b_107_0 : bothSeg evalE (oGrid.idx 107) (oGrid.dm 107) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 107) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3529611503586332120365140631971458904354759487994666256575076896105227425088⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_107_400 : bothSeg evalE (oGrid.idx 107) (oGrid.dm 107) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 107) oGrid.kl oGrid.kr 400 400 ⟨false,
  3529611503586332120365140631971458904354759487994666256575076896105227425088⟩ ⟨false, 0⟩ ⟨false,
  5698790103533500863989446880191816284107608843156560865730014591307093033298⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_107_800 : bothSeg evalE (oGrid.idx 107) (oGrid.dm 107) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 107) oGrid.kl oGrid.kr 400 800 ⟨false,
  5698790103533500863989446880191816284107608843156560865730014591307093033298⟩ ⟨false, 0⟩ ⟨false,
  6511525834956868745947779608603113166724672757696736665636165100969676988620⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_107_1200 : bothSeg evalE (oGrid.idx 107) (oGrid.dm 107) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 107) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6511525834956868745947779608603113166724672757696736665636165100969676988620⟩ ⟨false, 0⟩ ⟨false,
  6648841700787842629812912087364439135496646077534101740655465440517911301096⟩ ⟨false,
  509250359973758811508377744984182765132139623457771111785558107895112692⟩ = true := by
  decide +kernel

theorem b_107_1600 : bothSeg evalE (oGrid.idx 107) (oGrid.dm 107) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 107) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6648841700787842629812912087364439135496646077534101740655465440517911301096⟩ ⟨false,
  509250359973758811508377744984182765132139623457771111785558107895112692⟩ ⟨false,
  6466846913053414530330517600189795503495227133493593044705495406742865601012⟩ ⟨false,
  182764775402706361120452038966476768573731671959632383787938079345282901906⟩ = true := by
  decide +kernel

theorem b_107_2000 : bothSeg evalE (oGrid.idx 107) (oGrid.dm 107) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 107) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6466846913053414530330517600189795503495227133493593044705495406742865601012⟩ ⟨false,
  182764775402706361120452038966476768573731671959632383787938079345282901906⟩ ⟨false,
  6409101348220104685916435724060785441402704920856545789541307648041623896838⟩ ⟨false,
  241221895905420395241574375633769562601466011902913870021242241233193625746⟩ = true := by
  decide +kernel

theorem b_107_2400 : bothLoop evalE (oGrid.idx 107) (oGrid.dm 107) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 107) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6409101348220104685916435724060785441402704920856545789541307648041623896838⟩ ⟨false,
  241221895905420395241574375633769562601466011902913870021242241233193625746⟩ = true := by
  decide +kernel

theorem o_row_107 : oGrid.row evalE 107 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_107_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_107_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_107_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_107_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_107_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_107_2000).1
    (bothLoop_sound b_107_2400).1))))))

theorem n_row_107 : nGrid.row evalE 107 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_107_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_107_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_107_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_107_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_107_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_107_2000).2 (bothLoop_sound b_107_2400).2))))))

end SandierSerfaty.CertData.Box
