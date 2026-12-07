/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 396–407

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_396_0 : bothSeg evalE (oGrid.idx 396) (oGrid.dm 396) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 396) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1043183363053690329107083853009537655353611688786720389649972220799126103320⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_396_400 : bothSeg evalE (oGrid.idx 396) (oGrid.dm 396) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 396) oGrid.kl oGrid.kr 400 400 ⟨false,
  1043183363053690329107083853009537655353611688786720389649972220799126103320⟩ ⟨false, 0⟩ ⟨false,
  1663154759479164763436007355200995202736694980155349469320996090206446682098⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_396_800 : bothSeg evalE (oGrid.idx 396) (oGrid.dm 396) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 396) oGrid.kl oGrid.kr 400 800 ⟨false,
  1663154759479164763436007355200995202736694980155349469320996090206446682098⟩ ⟨false, 0⟩ ⟨false,
  1843176010940329952685007111787701401190926815053371163379497430118031065358⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_396_1200 : bothSeg evalE (oGrid.idx 396) (oGrid.dm 396) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 396) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1843176010940329952685007111787701401190926815053371163379497430118031065358⟩ ⟨false, 0⟩ ⟨false,
  1791127300558307558956196363833718422631387166566870298957000530025979819628⟩ ⟨false,
  56209234827839800402476027039055928883043750918804117882844953500845337110⟩ = true := by
  decide +kernel

theorem b_396_1600 : bothSeg evalE (oGrid.idx 396) (oGrid.dm 396) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 396) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1791127300558307558956196363833718422631387166566870298957000530025979819628⟩ ⟨false,
  56209234827839800402476027039055928883043750918804117882844953500845337110⟩ ⟨false,
  1661439839483216480261539120862285006164766188762149907052458439607955585430⟩ ⟨false,
  185896695902930879097133270010489345349664728723524509787387043918869571308⟩ = true := by
  decide +kernel

theorem b_396_2000 : bothSeg evalE (oGrid.idx 396) (oGrid.dm 396) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 396) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1661439839483216480261539120862285006164766188762149907052458439607955585430⟩ ⟨false,
  185896695902930879097133270010489345349664728723524509787387043918869571308⟩ ⟨false,
  1662291149941365293744586340928166478279274326661950762501301578538948313972⟩ ⟨false,
  192854115213031534024038265495592457843984779401775306898952436380940132462⟩ = true := by
  decide +kernel

theorem b_396_2400 : bothLoop evalE (oGrid.idx 396) (oGrid.dm 396) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 396) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1662291149941365293744586340928166478279274326661950762501301578538948313972⟩ ⟨false,
  192854115213031534024038265495592457843984779401775306898952436380940132462⟩ = true := by
  decide +kernel

theorem o_row_396 : oGrid.row evalE 396 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_396_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_396_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_396_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_396_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_396_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_396_2000).1
    (bothLoop_sound b_396_2400).1))))))

theorem n_row_396 : nGrid.row evalE 396 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_396_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_396_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_396_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_396_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_396_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_396_2000).2 (bothLoop_sound b_396_2400).2))))))

theorem b_397_0 : bothSeg evalE (oGrid.idx 397) (oGrid.dm 397) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 397) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1038013072683902806042715466738645783215656026011651995284363527242648457030⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_397_400 : bothSeg evalE (oGrid.idx 397) (oGrid.dm 397) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 397) oGrid.kl oGrid.kr 400 400 ⟨false,
  1038013072683902806042715466738645783215656026011651995284363527242648457030⟩ ⟨false, 0⟩ ⟨false,
  1654658496643825691188894356402895516433564928238425966328207992715816956068⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_397_800 : bothSeg evalE (oGrid.idx 397) (oGrid.dm 397) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 397) oGrid.kl oGrid.kr 400 800 ⟨false,
  1654658496643825691188894356402895516433564928238425966328207992715816956068⟩ ⟨false, 0⟩ ⟨false,
  1833311753423483007160162159063192294088678602846740531499890622413756150112⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_397_1200 : bothSeg evalE (oGrid.idx 397) (oGrid.dm 397) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 397) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1833311753423483007160162159063192294088678602846740531499890622413756150112⟩ ⟨false, 0⟩ ⟨false,
  1780639397860049749580514738682878764649418650917695813096202316268549934724⟩ ⟨false,
  56713256366541826312437530928062095882151016066697466021986486970262633124⟩ = true := by
  decide +kernel

theorem b_397_1600 : bothSeg evalE (oGrid.idx 397) (oGrid.dm 397) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 397) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1780639397860049749580514738682878764649418650917695813096202316268549934724⟩ ⟨false,
  56713256366541826312437530928062095882151016066697466021986486970262633124⟩ ⟨false,
  1651542279858456983044091574827373160070792942871219926677387385296831686820⟩ ⟨false,
  185810374368134592848860694783567700460776724113173352440801417941980881028⟩ = true := by
  decide +kernel

theorem b_397_2000 : bothSeg evalE (oGrid.idx 397) (oGrid.dm 397) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 397) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1651542279858456983044091574827373160070792942871219926677387385296831686820⟩ ⟨false,
  185810374368134592848860694783567700460776724113173352440801417941980881028⟩ ⟨false,
  1652412381177707407246666814556252938526043025609698367486967902827257413910⟩ ⟨false,
  192765689425372138005526531341918798072414075154184306923344066675796646348⟩ = true := by
  decide +kernel

theorem b_397_2400 : bothLoop evalE (oGrid.idx 397) (oGrid.dm 397) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 397) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1652412381177707407246666814556252938526043025609698367486967902827257413910⟩ ⟨false,
  192765689425372138005526531341918798072414075154184306923344066675796646348⟩ = true := by
  decide +kernel

theorem o_row_397 : oGrid.row evalE 397 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_397_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_397_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_397_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_397_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_397_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_397_2000).1
    (bothLoop_sound b_397_2400).1))))))

theorem n_row_397 : nGrid.row evalE 397 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_397_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_397_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_397_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_397_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_397_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_397_2000).2 (bothLoop_sound b_397_2400).2))))))

theorem b_398_0 : bothSeg evalE (oGrid.idx 398) (oGrid.dm 398) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 398) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1032860848089733342422027945835019445998587231893541023405673900244265633386⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_398_400 : bothSeg evalE (oGrid.idx 398) (oGrid.dm 398) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 398) oGrid.kl oGrid.kr 400 400 ⟨false,
  1032860848089733342422027945835019445998587231893541023405673900244265633386⟩ ⟨false, 0⟩ ⟨false,
  1646191725436394633915280482136846543636941122004364184499645139802052120130⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_398_800 : bothSeg evalE (oGrid.idx 398) (oGrid.dm 398) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 398) oGrid.kl oGrid.kr 400 800 ⟨false,
  1646191725436394633915280482136846543636941122004364184499645139802052120130⟩ ⟨false, 0⟩ ⟨false,
  1823482009919426387847608887567002007575889994311692820186346087830479429872⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_398_1200 : bothSeg evalE (oGrid.idx 398) (oGrid.dm 398) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 398) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1823482009919426387847608887567002007575889994311692820186346087830479429872⟩ ⟨false, 0⟩ ⟨false,
  1770187097228362152029964010159466323913730116633396987259696701715085357590⟩ ⟨false,
  57218172246244012327489517484479544785850900530975881132630807387558771818⟩ = true := by
  decide +kernel

theorem b_398_1600 : bothSeg evalE (oGrid.idx 398) (oGrid.dm 398) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 398) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1770187097228362152029964010159466323913730116633396987259696701715085357590⟩ ⟨false,
  57218172246244012327489517484479544785850900530975881132630807387558771818⟩ ⟨false,
  1641681783377376695507738141540349160102709882991646449550340869036894407864⟩ ⟨false,
  185723486097229468849715386103596708596871134172726418841986640065749721544⟩ = true := by
  decide +kernel

theorem b_398_2000 : bothSeg evalE (oGrid.idx 398) (oGrid.dm 398) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 398) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1641681783377376695507738141540349160102709882991646449550340869036894407864⟩ ⟨false,
  185723486097229468849715386103596708596871134172726418841986640065749721544⟩ ⟨false,
  1642570405773109163142983641405596715473606592563301816507742345632819426948⟩ ⟨false,
  192676876284779594347036494470365513818273538626396716972303671339472988880⟩ = true := by
  decide +kernel

theorem b_398_2400 : bothLoop evalE (oGrid.idx 398) (oGrid.dm 398) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 398) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1642570405773109163142983641405596715473606592563301816507742345632819426948⟩ ⟨false,
  192676876284779594347036494470365513818273538626396716972303671339472988880⟩ = true := by
  decide +kernel

theorem o_row_398 : oGrid.row evalE 398 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_398_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_398_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_398_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_398_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_398_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_398_2000).1
    (bothLoop_sound b_398_2400).1))))))

theorem n_row_398 : nGrid.row evalE 398 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_398_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_398_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_398_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_398_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_398_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_398_2000).2 (bothLoop_sound b_398_2400).2))))))

theorem b_399_0 : bothSeg evalE (oGrid.idx 399) (oGrid.dm 399) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 399) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1027726645078354722655614342638537161925731796732358698272894039440101233910⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_399_400 : bothSeg evalE (oGrid.idx 399) (oGrid.dm 399) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 399) oGrid.kl oGrid.kr 400 400 ⟨false,
  1027726645078354722655614342638537161925731796732358698272894039440101233910⟩ ⟨false, 0⟩ ⟨false,
  1637754352849131303748842918311863174049968243164243749444338710868223496496⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_399_800 : bothSeg evalE (oGrid.idx 399) (oGrid.dm 399) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 399) oGrid.kl oGrid.kr 400 800 ⟨false,
  1637754352849131303748842918311863174049968243164243749444338710868223496496⟩ ⟨false, 0⟩ ⟨false,
  1813686551561591148688559766908373167294965135012809205706864632770845909890⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_399_1200 : bothSeg evalE (oGrid.idx 399) (oGrid.dm 399) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 399) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1813686551561591148688559766908373167294965135012809205706864632770845909890⟩ ⟨false, 0⟩ ⟨false,
  1759770251301003349471860313319413510551614165592777886396784659902988788654⟩ ⟨false,
  57724278581848478049433526093328551297048621805905995296387811850751424436⟩ = true := by
  decide +kernel

theorem b_399_1600 : bothSeg evalE (oGrid.idx 399) (oGrid.dm 399) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 399) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1759770251301003349471860313319413510551614165592777886396784659902988788654⟩ ⟨false,
  57724278581848478049433526093328551297048621805905995296387811850751424436⟩ ⟨false,
  1631858040722699236801941090588943258206289808178182875296931764745452558612⟩ ⟨false,
  185636489160152590719352748823798803642372979220501006396240707008287654478⟩ = true := by
  decide +kernel

theorem b_399_2000 : bothSeg evalE (oGrid.idx 399) (oGrid.dm 399) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 399) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1631858040722699236801941090588943258206289808178182875296931764745452558612⟩ ⟨false,
  185636489160152590719352748823798803642372979220501006396240707008287654478⟩ ⟨false,
  1632764958187329735615991347830201772124117132885276861198240653165876089224⟩ ⟨false,
  192587718030786160472864139582054465382088861918250162936874842909785083582⟩ = true := by
  decide +kernel

theorem b_399_2400 : bothLoop evalE (oGrid.idx 399) (oGrid.dm 399) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 399) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1632764958187329735615991347830201772124117132885276861198240653165876089224⟩ ⟨false,
  192587718030786160472864139582054465382088861918250162936874842909785083582⟩ = true := by
  decide +kernel

theorem o_row_399 : oGrid.row evalE 399 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_399_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_399_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_399_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_399_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_399_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_399_2000).1
    (bothLoop_sound b_399_2400).1))))))

theorem n_row_399 : nGrid.row evalE 399 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_399_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_399_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_399_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_399_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_399_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_399_2000).2 (bothLoop_sound b_399_2400).2))))))

theorem b_400_0 : bothSeg evalE (oGrid.idx 400) (oGrid.dm 400) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 400) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1022610411308719091977553848724595745679560098986225275509003212480903701082⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_400_400 : bothSeg evalE (oGrid.idx 400) (oGrid.dm 400) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 400) oGrid.kl oGrid.kr 400 400 ⟨false,
  1022610411308719091977553848724595745679560098986225275509003212480903701082⟩ ⟨false, 0⟩ ⟨false,
  1629346305420376283996675320742074445309774619504294773747629135478213403426⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_400_800 : bothSeg evalE (oGrid.idx 400) (oGrid.dm 400) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 400) oGrid.kl oGrid.kr 400 800 ⟨false,
  1629346305420376283996675320742074445309774619504294773747629135478213403426⟩ ⟨false, 0⟩ ⟨false,
  1803925455753432721830678602322648535348171452243691823290870775222217972940⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_400_1200 : bothSeg evalE (oGrid.idx 400) (oGrid.dm 400) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 400) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1803925455753432721830678602322648535348171452243691823290870775222217972940⟩ ⟨false, 0⟩ ⟨false,
  1749389244868548403253985130958049483111034451476602270928510171972616036110⟩ ⟨false,
  58231369849404914071259615870319892357580555239915130890157349295095410530⟩ = true := by
  decide +kernel

theorem b_400_1600 : bothSeg evalE (oGrid.idx 400) (oGrid.dm 400) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 400) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1749389244868548403253985130958049483111034451476602270928510171972616036110⟩ ⟨false,
  58231369849404914071259615870319892357580555239915130890157349295095410530⟩ ⟨false,
  1622071241864060102230513025137501989143791829422316624350529026456419381344⟩ ⟨false,
  185549372853893215094731721690867386324823177294200777468138494811292065296⟩ = true := by
  decide +kernel

theorem b_400_2000 : bothSeg evalE (oGrid.idx 400) (oGrid.dm 400) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 400) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1622071241864060102230513025137501989143791829422316624350529026456419381344⟩ ⟨false,
  185549372853893215094731721690867386324823177294200777468138494811292065296⟩ ⟨false,
  1622996279063464417878765714975833215894491851140934768043169249478858176570⟩ ⟨false,
  192499135039798332534977432365599100056089287117755012326517457732556879400⟩ = true := by
  decide +kernel

theorem b_400_2400 : bothLoop evalE (oGrid.idx 400) (oGrid.dm 400) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 400) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1622996279063464417878765714975833215894491851140934768043169249478858176570⟩ ⟨false,
  192499135039798332534977432365599100056089287117755012326517457732556879400⟩ = true := by
  decide +kernel

theorem o_row_400 : oGrid.row evalE 400 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_400_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_400_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_400_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_400_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_400_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_400_2000).1
    (bothLoop_sound b_400_2400).1))))))

theorem n_row_400 : nGrid.row evalE 400 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_400_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_400_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_400_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_400_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_400_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_400_2000).2 (bothLoop_sound b_400_2400).2))))))

theorem b_401_0 : bothSeg evalE (oGrid.idx 401) (oGrid.dm 401) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 401) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1017512102226780014997309022820042850973708047795968523398055097405980247368⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_401_400 : bothSeg evalE (oGrid.idx 401) (oGrid.dm 401) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 401) oGrid.kl oGrid.kr 400 400 ⟨false,
  1017512102226780014997309022820042850973708047795968523398055097405980247368⟩ ⟨false, 0⟩ ⟨false,
  1620967520400791615519772603491594922103854124925093482087806498971257552200⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_401_800 : bothSeg evalE (oGrid.idx 401) (oGrid.dm 401) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 401) oGrid.kl oGrid.kr 400 800 ⟨false,
  1620967520400791615519772603491594922103854124925093482087806498971257552200⟩ ⟨false, 0⟩ ⟨false,
  1794198623699962105560137437061613355940685469147867660336358249678555262396⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_401_1200 : bothSeg evalE (oGrid.idx 401) (oGrid.dm 401) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 401) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1794198623699962105560137437061613355940685469147867660336358249678555262396⟩ ⟨false, 0⟩ ⟨false,
  1739044002729504387747654902742195473554386791962732925135064623051604504698⟩ ⟨false,
  58738592019349552512956278862348540470538892434756242206502112058112651942⟩ = true := by
  decide +kernel

theorem b_401_1600 : bothSeg evalE (oGrid.idx 401) (oGrid.dm 401) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 401) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1739044002729504387747654902742195473554386791962732925135064623051604504698⟩ ⟨false,
  58738592019349552512956278862348540470538892434756242206502112058112651942⟩ ⟨false,
  1612321099455214047329229037588061097147165573024562279849475152689923012788⟩ ⟨false,
  185461495293639892931382144016482916877760111372926887492091582419794143852⟩ = true := by
  decide +kernel

theorem b_401_2000 : bothSeg evalE (oGrid.idx 401) (oGrid.dm 401) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 401) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1612321099455214047329229037588061097147165573024562279849475152689923012788⟩ ⟨false,
  185461495293639892931382144016482916877760111372926887492091582419794143852⟩ ⟨false,
  1613264139829731587568367869544526045276738646910581757852582559283735225378⟩ ⟨false,
  192409746055884299180201890122926620522558299485271600359955951730937802970⟩ = true := by
  decide +kernel

theorem b_401_2400 : bothLoop evalE (oGrid.idx 401) (oGrid.dm 401) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 401) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1613264139829731587568367869544526045276738646910581757852582559283735225378⟩ ⟨false,
  192409746055884299180201890122926620522558299485271600359955951730937802970⟩ = true := by
  decide +kernel

theorem o_row_401 : oGrid.row evalE 401 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_401_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_401_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_401_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_401_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_401_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_401_2000).1
    (bothLoop_sound b_401_2400).1))))))

theorem n_row_401 : nGrid.row evalE 401 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_401_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_401_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_401_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_401_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_401_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_401_2000).2 (bothLoop_sound b_401_2400).2))))))

theorem b_402_0 : bothSeg evalE (oGrid.idx 402) (oGrid.dm 402) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 402) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1012431673177755861213706827968823837934344365412119566352938780222536949638⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_402_400 : bothSeg evalE (oGrid.idx 402) (oGrid.dm 402) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 402) oGrid.kl oGrid.kr 400 400 ⟨false,
  1012431673177755861213706827968823837934344365412119566352938780222536949638⟩ ⟨false, 0⟩ ⟨false,
  1612617936771623671720973699407790330900477615231246236617285749129148860324⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_402_800 : bothSeg evalE (oGrid.idx 402) (oGrid.dm 402) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 402) oGrid.kl oGrid.kr 400 800 ⟨false,
  1612617936771623671720973699407790330900477615231246236617285749129148860324⟩ ⟨false, 0⟩ ⟨false,
  1784505870986550478533714626633741691161610268932756763847616349046239348618⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_402_1200 : bothSeg evalE (oGrid.idx 402) (oGrid.dm 402) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 402) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1784505870986550478533714626633741691161610268932756763847616349046239348618⟩ ⟨false, 0⟩ ⟨false,
  1728734748607091126213594203996287121304492482869723532739125507965495652258⟩ ⟨false,
  59245715761279924683245354122667180369983434877598681466641115365130573908⟩ = true := by
  decide +kernel

theorem b_402_1600 : bothSeg evalE (oGrid.idx 402) (oGrid.dm 402) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 402) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1728734748607091126213594203996287121304492482869723532739125507965495652258⟩ ⟨false,
  59245715761279924683245354122667180369983434877598681466641115365130573908⟩ ⟨false,
  1602607708608257271447346192529688720149774309354678431824261611285166323864⟩ ⟨false,
  185372755760113779449493365589265581524701608392643782381505012045459902302⟩ = true := by
  decide +kernel

theorem b_402_2000 : bothSeg evalE (oGrid.idx 402) (oGrid.dm 402) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 402) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1602607708608257271447346192529688720149774309354678431824261611285166323864⟩ ⟨false,
  185372755760113779449493365589265581524701608392643782381505012045459902302⟩ ⟨false,
  1603568693685677337615769461687559751457461468605594710732812342981527883806⟩ ⟨false,
  192319391692010833802038398764219945666111938616877222594180083203720054730⟩ = true := by
  decide +kernel

theorem b_402_2400 : bothLoop evalE (oGrid.idx 402) (oGrid.dm 402) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 402) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1603568693685677337615769461687559751457461468605594710732812342981527883806⟩ ⟨false,
  192319391692010833802038398764219945666111938616877222594180083203720054730⟩ = true := by
  decide +kernel

theorem o_row_402 : oGrid.row evalE 402 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_402_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_402_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_402_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_402_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_402_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_402_2000).1
    (bothLoop_sound b_402_2400).1))))))

theorem n_row_402 : nGrid.row evalE 402 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_402_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_402_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_402_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_402_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_402_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_402_2000).2 (bothLoop_sound b_402_2400).2))))))

theorem b_403_0 : bothSeg evalE (oGrid.idx 403) (oGrid.dm 403) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 403) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1007369071249775503038298465613923155939538555081372317378056023639751011820⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_403_400 : bothSeg evalE (oGrid.idx 403) (oGrid.dm 403) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 403) oGrid.kl oGrid.kr 400 400 ⟨false,
  1007369071249775503038298465613923155939538555081372317378056023639751011820⟩ ⟨false, 0⟩ ⟨false,
  1604297460325599417977860083374751523207757912348935153454432922796822777640⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_403_800 : bothSeg evalE (oGrid.idx 403) (oGrid.dm 403) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 403) oGrid.kl oGrid.kr 400 800 ⟨false,
  1604297460325599417977860083374751523207757912348935153454432922796822777640⟩ ⟨false, 0⟩ ⟨false,
  1774847236037573852251052342882588221053065381106107815631351046337275918536⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_403_1200 : bothSeg evalE (oGrid.idx 403) (oGrid.dm 403) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 403) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1774847236037573852251052342882588221053065381106107815631351046337275918536⟩ ⟨false, 0⟩ ⟨false,
  1718461424136863044186376774294567974546907428943488101552544427441091622926⟩ ⟨false,
  59753848026160828703943232479365493460237206912193471965049889902164150878⟩ = true := by
  decide +kernel

theorem b_403_1600 : bothSeg evalE (oGrid.idx 403) (oGrid.dm 403) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 403) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1718461424136863044186376774294567974546907428943488101552544427441091622926⟩ ⟨false,
  59753848026160828703943232479365493460237206912193471965049889902164150878⟩ ⟨false,
  1592930994602217586284832301737126462095739369844323407181831742786820768850⟩ ⟨false,
  185284277560806286605487705036807005911405266011358166335762574556435004954⟩ = true := by
  decide +kernel

theorem b_403_2000 : bothSeg evalE (oGrid.idx 403) (oGrid.dm 403) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 403) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1592930994602217586284832301737126462095739369844323407181831742786820768850⟩ ⟨false,
  185284277560806286605487705036807005911405266011358166335762574556435004954⟩ ⟨false,
  1593909967656823149968961094373485372451062002388707538267178813223112709700⟩ ⟨false,
  192229791780435777659324761683416235242800607659721503022288484410314683938⟩ = true := by
  decide +kernel

theorem b_403_2400 : bothLoop evalE (oGrid.idx 403) (oGrid.dm 403) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 403) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1593909967656823149968961094373485372451062002388707538267178813223112709700⟩ ⟨false,
  192229791780435777659324761683416235242800607659721503022288484410314683938⟩ = true := by
  decide +kernel

theorem o_row_403 : oGrid.row evalE 403 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_403_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_403_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_403_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_403_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_403_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_403_2000).1
    (bothLoop_sound b_403_2400).1))))))

theorem n_row_403 : nGrid.row evalE 403 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_403_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_403_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_403_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_403_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_403_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_403_2000).2 (bothLoop_sound b_403_2400).2))))))

theorem b_404_0 : bothSeg evalE (oGrid.idx 404) (oGrid.dm 404) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 404) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1002324251993145014279500848793031614414797715226402606443312738434312919146⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_404_400 : bothSeg evalE (oGrid.idx 404) (oGrid.dm 404) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 404) oGrid.kl oGrid.kr 400 400 ⟨false,
  1002324251993145014279500848793031614414797715226402606443312738434312919146⟩ ⟨false, 0⟩ ⟨false,
  1596006029923042576901146649193804909938874931230337188608211084383527047722⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_404_800 : bothSeg evalE (oGrid.idx 404) (oGrid.dm 404) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 404) oGrid.kl oGrid.kr 400 800 ⟨false,
  1596006029923042576901146649193804909938874931230337188608211084383527047722⟩ ⟨false, 0⟩ ⟨false,
  1765222612596625845781742864163502319292131953267382222605818503850896443192⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_404_1200 : bothSeg evalE (oGrid.idx 404) (oGrid.dm 404) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 404) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1765222612596625845781742864163502319292131953267382222605818503850896443192⟩ ⟨false, 0⟩ ⟨false,
  1708224279127629488409481604010319448922694488642331092491931938399519651890⟩ ⟨false,
  60261552288087498446128479234272390553797323225101853031417669349340263260⟩ = true := by
  decide +kernel

theorem b_404_1600 : bothSeg evalE (oGrid.idx 404) (oGrid.dm 404) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 404) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1708224279127629488409481604010319448922694488642331092491931938399519651890⟩ ⟨false,
  60261552288087498446128479234272390553797323225101853031417669349340263260⟩ ⟨false,
  1583290881896115481040422365825589693541488835757761320804277209578561687784⟩ ⟨false,
  185194949519601505815187717419002145935002976109671624719072398170298227366⟩ = true := by
  decide +kernel

theorem b_404_2000 : bothSeg evalE (oGrid.idx 404) (oGrid.dm 404) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 404) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1583290881896115481040422365825589693541488835757761320804277209578561687784⟩ ⟨false,
  185194949519601505815187717419002145935002976109671624719072398170298227366⟩ ⟨false,
  1584287893153868387393835529198438721714803976360306650526900386169385344570⟩ ⟨false,
  192139222385180554697486197327080558811473095577410721160164015667141371962⟩ = true := by
  decide +kernel

theorem b_404_2400 : bothLoop evalE (oGrid.idx 404) (oGrid.dm 404) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 404) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1584287893153868387393835529198438721714803976360306650526900386169385344570⟩ ⟨false,
  192139222385180554697486197327080558811473095577410721160164015667141371962⟩ = true := by
  decide +kernel

theorem o_row_404 : oGrid.row evalE 404 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_404_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_404_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_404_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_404_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_404_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_404_2000).1
    (bothLoop_sound b_404_2400).1))))))

theorem n_row_404 : nGrid.row evalE 404 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_404_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_404_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_404_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_404_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_404_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_404_2000).2 (bothLoop_sound b_404_2400).2))))))

theorem b_405_0 : bothSeg evalE (oGrid.idx 405) (oGrid.dm 405) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 405) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  997297171294963145717535258686638801653328759653668129021154339598633265644⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_405_400 : bothSeg evalE (oGrid.idx 405) (oGrid.dm 405) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 405) oGrid.kl oGrid.kr 400 400 ⟨false,
  997297171294963145717535258686638801653328759653668129021154339598633265644⟩ ⟨false, 0⟩ ⟨false,
  1587743565882708844858480238778632123363295655665866369794291715856822176012⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_405_800 : bothSeg evalE (oGrid.idx 405) (oGrid.dm 405) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 405) oGrid.kl oGrid.kr 400 800 ⟨false,
  1587743565882708844858480238778632123363295655665866369794291715856822176012⟩ ⟨false, 0⟩ ⟨false,
  1755631805829316009724515654237730053350423621550274852343001953318610461790⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_405_1200 : bothSeg evalE (oGrid.idx 405) (oGrid.dm 405) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 405) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1755631805829316009724515654237730053350423621550274852343001953318610461790⟩ ⟨false, 0⟩ ⟨false,
  1698023096723375445327978864946460822850922962773766432856013353522435219132⟩ ⟨false,
  60768779728717136618654602987056264464798468962889063567572968203747948000⟩ = true := by
  decide +kernel

theorem b_405_1600 : bothSeg evalE (oGrid.idx 405) (oGrid.dm 405) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 405) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1698023096723375445327978864946460822850922962773766432856013353522435219132⟩ ⟨false,
  60768779728717136618654602987056264464798468962889063567572968203747948000⟩ ⟨false,
  1573687009648156181978444361472141426695738428580452520633359132957052696648⟩ ⟨false,
  185104866803936399968189106461375660619983003156202975790227188769130470484⟩ = true := by
  decide +kernel

theorem b_405_2000 : bothSeg evalE (oGrid.idx 405) (oGrid.dm 405) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 405) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1573687009648156181978444361472141426695738428580452520633359132957052696648⟩ ⟨false,
  185104866803936399968189106461375660619983003156202975790227188769130470484⟩ ⟨false,
  1574702190463499263546669299702004403836162888050995438327824698781788291070⟩ ⟨false,
  192047491541284037736673775936893410423149647736608297879244216098799814618⟩ = true := by
  decide +kernel

theorem b_405_2400 : bothLoop evalE (oGrid.idx 405) (oGrid.dm 405) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 405) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1574702190463499263546669299702004403836162888050995438327824698781788291070⟩ ⟨false,
  192047491541284037736673775936893410423149647736608297879244216098799814618⟩ = true := by
  decide +kernel

theorem o_row_405 : oGrid.row evalE 405 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_405_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_405_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_405_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_405_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_405_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_405_2000).1
    (bothLoop_sound b_405_2400).1))))))

theorem n_row_405 : nGrid.row evalE 405 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_405_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_405_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_405_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_405_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_405_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_405_2000).2 (bothLoop_sound b_405_2400).2))))))

theorem b_406_0 : bothSeg evalE (oGrid.idx 406) (oGrid.dm 406) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 406) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  992287780637592455580537464215133694628864583615291029764502079207220325980⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_406_400 : bothSeg evalE (oGrid.idx 406) (oGrid.dm 406) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 406) oGrid.kl oGrid.kr 400 400 ⟨false,
  992287780637592455580537464215133694628864583615291029764502079207220325980⟩ ⟨false, 0⟩ ⟨false,
  1579510021813514471152368710848199910825457423014139280395149179789716824836⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_406_800 : bothSeg evalE (oGrid.idx 406) (oGrid.dm 406) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 406) oGrid.kl oGrid.kr 400 800 ⟨false,
  1579510021813514471152368710848199910825457423014139280395149179789716824836⟩ ⟨false, 0⟩ ⟨false,
  1746074893817164698638140987605861766645192366719015796651451888710582340674⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_406_1200 : bothSeg evalE (oGrid.idx 406) (oGrid.dm 406) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 406) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1746074893817164698638140987605861766645192366719015796651451888710582340674⟩ ⟨false, 0⟩ ⟨false,
  1687858224595717990456534856077514446852555930441590778568606897718283821372⟩ ⟨false,
  61276191178836113016854982918659061839715871454143285046321661008746214008⟩ = true := by
  decide +kernel

theorem b_406_1600 : bothSeg evalE (oGrid.idx 406) (oGrid.dm 406) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 406) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1687858224595717990456534856077514446852555930441590778568606897718283821372⟩ ⟨false,
  61276191178836113016854982918659061839715871454143285046321661008746214008⟩ ⟨false,
  1564119563168502209170306667035615835327229377563719154865415140516353683076⟩ ⟨false,
  185014852606051894303083171960557673365042424332014908749513418210676352304⟩ = true := by
  decide +kernel

theorem b_406_2000 : bothSeg evalE (oGrid.idx 406) (oGrid.dm 406) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 406) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1564119563168502209170306667035615835327229377563719154865415140516353683076⟩ ⟨false,
  185014852606051894303083171960557673365042424332014908749513418210676352304⟩ ⟨false,
  1565153102269826748356490576457961762962189206400796690882846424545738959278⟩ ⟨false,
  191955894647255211619513959148152951564258648512586342963633850734596808918⟩ = true := by
  decide +kernel

theorem b_406_2400 : bothLoop evalE (oGrid.idx 406) (oGrid.dm 406) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 406) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1565153102269826748356490576457961762962189206400796690882846424545738959278⟩ ⟨false,
  191955894647255211619513959148152951564258648512586342963633850734596808918⟩ = true := by
  decide +kernel

theorem o_row_406 : oGrid.row evalE 406 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_406_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_406_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_406_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_406_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_406_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_406_2000).1
    (bothLoop_sound b_406_2400).1))))))

theorem n_row_406 : nGrid.row evalE 406 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_406_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_406_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_406_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_406_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_406_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_406_2000).2 (bothLoop_sound b_406_2400).2))))))

theorem b_407_0 : bothSeg evalE (oGrid.idx 407) (oGrid.dm 407) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 407) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  987296031410783927257035975430307077011535773024888650494913492325260122196⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_407_400 : bothSeg evalE (oGrid.idx 407) (oGrid.dm 407) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 407) oGrid.kl oGrid.kr 400 400 ⟨false,
  987296031410783927257035975430307077011535773024888650494913492325260122196⟩ ⟨false, 0⟩ ⟨false,
  1571305298787697866038144164190333002975482766282844972698746649418604961836⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_407_800 : bothSeg evalE (oGrid.idx 407) (oGrid.dm 407) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 407) oGrid.kl oGrid.kr 400 800 ⟨false,
  1571305298787697866038144164190333002975482766282844972698746649418604961836⟩ ⟨false, 0⟩ ⟨false,
  1736551764361398501537116251772496401823907896247307673967092912685355105132⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_407_1200 : bothSeg evalE (oGrid.idx 407) (oGrid.dm 407) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 407) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1736551764361398501537116251772496401823907896247307673967092912685355105132⟩ ⟨false, 0⟩ ⟨false,
  1677729703612454766645184677069139487662504790689931697286226789603693613012⟩ ⟨false,
  61783306084644352765458264441565571037024468218721210116680129501214047898⟩ = true := by
  decide +kernel

theorem b_407_1600 : bothSeg evalE (oGrid.idx 407) (oGrid.dm 407) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 407) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1677729703612454766645184677069139487662504790689931697286226789603693613012⟩ ⟨false,
  61783306084644352765458264441565571037024468218721210116680129501214047898⟩ ⟨false,
  1554588420048082944611467355256592078078049944905908264456702045096935460316⟩ ⟨false,
  184924589649016174799175586254112980621479314002744642946204874007972200594⟩ = true := by
  decide +kernel

theorem b_407_2000 : bothSeg evalE (oGrid.idx 407) (oGrid.dm 407) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 407) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1554588420048082944611467355256592078078049944905908264456702045096935460316⟩ ⟨false,
  184924589649016174799175586254112980621479314002744642946204874007972200594⟩ ⟨false,
  1555640553512865862645257070783807940388289572670511247761724859315585883914⟩ ⟨false,
  191863787002802103147886938375107991888106440421894291302986972148256532502⟩ = true := by
  decide +kernel

theorem b_407_2400 : bothLoop evalE (oGrid.idx 407) (oGrid.dm 407) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 407) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1555640553512865862645257070783807940388289572670511247761724859315585883914⟩ ⟨false,
  191863787002802103147886938375107991888106440421894291302986972148256532502⟩ = true := by
  decide +kernel

theorem o_row_407 : oGrid.row evalE 407 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_407_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_407_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_407_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_407_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_407_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_407_2000).1
    (bothLoop_sound b_407_2400).1))))))

theorem n_row_407 : nGrid.row evalE 407 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_407_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_407_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_407_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_407_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_407_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_407_2000).2 (bothLoop_sound b_407_2400).2))))))

end SandierSerfaty.CertData.Box
