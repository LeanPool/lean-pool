/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1500–1511

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1500_0 : bothSeg evalE (oGrid.idx 1500) (oGrid.dm 1500) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1500) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  60969673476774652794059342104051919187976086475351670557209807720470772820⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1500_400 : bothSeg evalE (oGrid.idx 1500) (oGrid.dm 1500) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1500) oGrid.kl oGrid.kr 400 400 ⟨false,
  60969673476774652794059342104051919187976086475351670557209807720470772820⟩ ⟨false, 0⟩ ⟨false,
  132594483851017456753293883855899365616667010683489862081090570785486374450⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1500_800 : bothSeg evalE (oGrid.idx 1500) (oGrid.dm 1500) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1500) oGrid.kl oGrid.kr 400 800 ⟨false,
  132594483851017456753293883855899365616667010683489862081090570785486374450⟩ ⟨false, 0⟩ ⟨false,
  196378656017529942627062447242127075591435972969109644475490643543836977572⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1500_1200 : bothSeg evalE (oGrid.idx 1500) (oGrid.dm 1500) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1500) oGrid.kl oGrid.kr 400 1200 ⟨false,
  196378656017529942627062447242127075591435972969109644475490643543836977572⟩ ⟨false, 0⟩ ⟨false,
  304865016647572464086597109544559053413677200964424132112471962259582597276⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1500_1600 : bothSeg evalE (oGrid.idx 1500) (oGrid.dm 1500) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1500) oGrid.kl oGrid.kr 400 1600 ⟨false,
  304865016647572464086597109544559053413677200964424132112471962259582597276⟩ ⟨false, 0⟩ ⟨false,
  464205363232560798452678404048353657346169802149502302991068639179043870378⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1500_2000 : bothSeg evalE (oGrid.idx 1500) (oGrid.dm 1500) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1500) oGrid.kl oGrid.kr 400 2000 ⟨false,
  464205363232560798452678404048353657346169802149502302991068639179043870378⟩ ⟨false, 0⟩ ⟨false,
  672649221474578727130819959415906226999436816065960366584338677544151386844⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1500_2400 : bothLoop evalE (oGrid.idx 1500) (oGrid.dm 1500) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1500) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  672649221474578727130819959415906226999436816065960366584338677544151386844⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1500 : oGrid.row evalE 1500 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1500_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1500_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1500_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1500_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1500_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1500_2000).1
    (bothLoop_sound b_1500_2400).1))))))

theorem n_row_1500 : nGrid.row evalE 1500 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1500_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1500_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1500_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1500_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1500_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1500_2000).2 (bothLoop_sound b_1500_2400).2))))))

theorem b_1501_0 : bothSeg evalE (oGrid.idx 1501) (oGrid.dm 1501) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1501) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  61477981377240113911844658364708563948990906317683025460285203856380034432⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1501_400 : bothSeg evalE (oGrid.idx 1501) (oGrid.dm 1501) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1501) oGrid.kl oGrid.kr 400 400 ⟨false,
  61477981377240113911844658364708563948990906317683025460285203856380034432⟩ ⟨false, 0⟩ ⟨false,
  133073953536051921019095536978401954215498697939988907155550587849313678590⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1501_800 : bothSeg evalE (oGrid.idx 1501) (oGrid.dm 1501) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1501) oGrid.kl oGrid.kr 400 800 ⟨false,
  133073953536051921019095536978401954215498697939988907155550587849313678590⟩ ⟨false, 0⟩ ⟨false,
  197060601959700377435847795324418461045981765463596748672798541758550989322⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1501_1200 : bothSeg evalE (oGrid.idx 1501) (oGrid.dm 1501) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1501) oGrid.kl oGrid.kr 400 1200 ⟨false,
  197060601959700377435847795324418461045981765463596748672798541758550989322⟩ ⟨false, 0⟩ ⟨false,
  305853604904646310882345715492132652162664339508398654793710235792813374712⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1501_1600 : bothSeg evalE (oGrid.idx 1501) (oGrid.dm 1501) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1501) oGrid.kl oGrid.kr 400 1600 ⟨false,
  305853604904646310882345715492132652162664339508398654793710235792813374712⟩ ⟨false, 0⟩ ⟨false,
  465462116490640197173082842817860913197745834816792680618305952557344815920⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1501_2000 : bothSeg evalE (oGrid.idx 1501) (oGrid.dm 1501) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1501) oGrid.kl oGrid.kr 400 2000 ⟨false,
  465462116490640197173082842817860913197745834816792680618305952557344815920⟩ ⟨false, 0⟩ ⟨false,
  674143510275295227610724934919431247631520971573616608422787967276214101730⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1501_2400 : bothLoop evalE (oGrid.idx 1501) (oGrid.dm 1501) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1501) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  674143510275295227610724934919431247631520971573616608422787967276214101730⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1501 : oGrid.row evalE 1501 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1501_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1501_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1501_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1501_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1501_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1501_2000).1
    (bothLoop_sound b_1501_2400).1))))))

theorem n_row_1501 : nGrid.row evalE 1501 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1501_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1501_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1501_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1501_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1501_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1501_2000).2 (bothLoop_sound b_1501_2400).2))))))

theorem b_1502_0 : bothSeg evalE (oGrid.idx 1502) (oGrid.dm 1502) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1502) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  61984676092099518814397333130990918037919846013078979948689099217466081356⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1502_400 : bothSeg evalE (oGrid.idx 1502) (oGrid.dm 1502) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1502) oGrid.kl oGrid.kr 400 400 ⟨false,
  61984676092099518814397333130990918037919846013078979948689099217466081356⟩ ⟨false, 0⟩ ⟨false,
  133542109228506403044194908586947602596181155163423095860839787523616488204⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1502_800 : bothSeg evalE (oGrid.idx 1502) (oGrid.dm 1502) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1502) oGrid.kl oGrid.kr 400 800 ⟨false,
  133542109228506403044194908586947602596181155163423095860839787523616488204⟩ ⟨false, 0⟩ ⟨false,
  197736286231812891250363638668010106954403321585447432735730324648092279046⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1502_1200 : bothSeg evalE (oGrid.idx 1502) (oGrid.dm 1502) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1502) oGrid.kl oGrid.kr 400 1200 ⟨false,
  197736286231812891250363638668010106954403321585447432735730324648092279046⟩ ⟨false, 0⟩ ⟨false,
  306835911228079760616408530406926647251882694045813569047278710133900778148⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1502_1600 : bothSeg evalE (oGrid.idx 1502) (oGrid.dm 1502) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1502) oGrid.kl oGrid.kr 400 1600 ⟨false,
  306835911228079760616408530406926647251882694045813569047278710133900778148⟩ ⟨false, 0⟩ ⟨false,
  466712600938482092569249901014529118429409374695551248841256564876491155866⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1502_2000 : bothSeg evalE (oGrid.idx 1502) (oGrid.dm 1502) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1502) oGrid.kl oGrid.kr 400 2000 ⟨false,
  466712600938482092569249901014529118429409374695551248841256564876491155866⟩ ⟨false, 0⟩ ⟨false,
  675631561726468674302618186525603357739630425942836874584510181834281604694⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1502_2400 : bothLoop evalE (oGrid.idx 1502) (oGrid.dm 1502) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1502) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  675631561726468674302618186525603357739630425942836874584510181834281604694⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1502 : oGrid.row evalE 1502 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1502_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1502_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1502_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1502_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1502_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1502_2000).1
    (bothLoop_sound b_1502_2400).1))))))

theorem n_row_1502 : nGrid.row evalE 1502 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1502_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1502_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1502_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1502_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1502_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1502_2000).2 (bothLoop_sound b_1502_2400).2))))))

theorem b_1503_0 : bothSeg evalE (oGrid.idx 1503) (oGrid.dm 1503) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1503) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  62489487702829118580286593436647171009864564703999853087722042695062176774⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1503_400 : bothSeg evalE (oGrid.idx 1503) (oGrid.dm 1503) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1503) oGrid.kl oGrid.kr 400 400 ⟨false,
  62489487702829118580286593436647171009864564703999853087722042695062176774⟩ ⟨false, 0⟩ ⟨false,
  133998829217018688322109602683710294682008871454130484418570454620431628192⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1503_800 : bothSeg evalE (oGrid.idx 1503) (oGrid.dm 1503) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1503) oGrid.kl oGrid.kr 400 800 ⟨false,
  133998829217018688322109602683710294682008871454130484418570454620431628192⟩ ⟨false, 0⟩ ⟨false,
  198405514995320719923026997359311429258008247867933169816498699389680555846⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1503_1200 : bothSeg evalE (oGrid.idx 1503) (oGrid.dm 1503) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1503) oGrid.kl oGrid.kr 400 1200 ⟨false,
  198405514995320719923026997359311429258008247867933169816498699389680555846⟩ ⟨false, 0⟩ ⟨false,
  307811741748295735826575781918616034892438320958958072575736462270599121096⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1503_1600 : bothSeg evalE (oGrid.idx 1503) (oGrid.dm 1503) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1503) oGrid.kl oGrid.kr 400 1600 ⟨false,
  307811741748295735826575781918616034892438320958958072575736462270599121096⟩ ⟨false, 0⟩ ⟨false,
  467956622648760910610735297790828320490275019903336566423571575844180901606⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1503_2000 : bothSeg evalE (oGrid.idx 1503) (oGrid.dm 1503) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1503) oGrid.kl oGrid.kr 400 2000 ⟨false,
  467956622648760910610735297790828320490275019903336566423571575844180901606⟩ ⟨false, 0⟩ ⟨false,
  677113181840711499970620860791074740599086907063320988861820215839752536142⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1503_2400 : bothLoop evalE (oGrid.idx 1503) (oGrid.dm 1503) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1503) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  677113181840711499970620860791074740599086907063320988861820215839752536142⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1503 : oGrid.row evalE 1503 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1503_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1503_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1503_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1503_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1503_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1503_2000).1
    (bothLoop_sound b_1503_2400).1))))))

theorem n_row_1503 : nGrid.row evalE 1503 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1503_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1503_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1503_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1503_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1503_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1503_2000).2 (bothLoop_sound b_1503_2400).2))))))

theorem b_1504_0 : bothSeg evalE (oGrid.idx 1504) (oGrid.dm 1504) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1504) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  62992128897442899654902045552038046082801201706064052137126597201599915154⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1504_400 : bothSeg evalE (oGrid.idx 1504) (oGrid.dm 1504) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1504) oGrid.kl oGrid.kr 400 400 ⟨false,
  62992128897442899654902045552038046082801201706064052137126597201599915154⟩ ⟨false, 0⟩ ⟨false,
  134443978015680514593674095269172031528872639164963734658241190538921518516⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1504_800 : bothSeg evalE (oGrid.idx 1504) (oGrid.dm 1504) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1504) oGrid.kl oGrid.kr 400 800 ⟨false,
  134443978015680514593674095269172031528872639164963734658241190538921518516⟩ ⟨false, 0⟩ ⟨false,
  199068072706411084362260138857169594841639637369555747103657625283941852546⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1504_1200 : bothSeg evalE (oGrid.idx 1504) (oGrid.dm 1504) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1504) oGrid.kl oGrid.kr 400 1200 ⟨false,
  199068072706411084362260138857169594841639637369555747103657625283941852546⟩ ⟨false, 0⟩ ⟨false,
  308780880890553453315332063057422327382233918192104655006048081411542783932⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1504_1600 : bothSeg evalE (oGrid.idx 1504) (oGrid.dm 1504) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1504) oGrid.kl oGrid.kr 400 1600 ⟨false,
  308780880890553453315332063057422327382233918192104655006048081411542783932⟩ ⟨false, 0⟩ ⟨false,
  469193965989094937599391819124648343544686566392232232056858636218624210272⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1504_2000 : bothSeg evalE (oGrid.idx 1504) (oGrid.dm 1504) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1504) oGrid.kl oGrid.kr 400 2000 ⟨false,
  469193965989094937599391819124648343544686566392232232056858636218624210272⟩ ⟨false, 0⟩ ⟨false,
  678588154925659097781417266267478416616890176829812145435770938604197929246⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1504_2400 : bothLoop evalE (oGrid.idx 1504) (oGrid.dm 1504) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1504) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  678588154925659097781417266267478416616890176829812145435770938604197929246⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1504 : oGrid.row evalE 1504 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1504_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1504_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1504_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1504_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1504_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1504_2000).1
    (bothLoop_sound b_1504_2400).1))))))

theorem n_row_1504 : nGrid.row evalE 1504 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1504_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1504_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1504_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1504_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1504_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1504_2000).2 (bothLoop_sound b_1504_2400).2))))))

theorem b_1505_0 : bothSeg evalE (oGrid.idx 1505) (oGrid.dm 1505) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1505) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  63492299564528493600966097122583190729765173637387423249270567246783825160⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1505_400 : bothSeg evalE (oGrid.idx 1505) (oGrid.dm 1505) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1505) oGrid.kl oGrid.kr 400 400 ⟨false,
  63492299564528493600966097122583190729765173637387423249270567246783825160⟩ ⟨false, 0⟩ ⟨false,
  134877432984449207370782056993233097768716639909920587023984557101816770986⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1505_800 : bothSeg evalE (oGrid.idx 1505) (oGrid.dm 1505) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1505) oGrid.kl oGrid.kr 400 800 ⟨false,
  134877432984449207370782056993233097768716639909920587023984557101816770986⟩ ⟨false, 0⟩ ⟨false,
  199723759291612311780429731875633269172104838581807456816195952135099313858⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1505_1200 : bothSeg evalE (oGrid.idx 1505) (oGrid.dm 1505) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1505) oGrid.kl oGrid.kr 400 1200 ⟨false,
  199723759291612311780429731875633269172104838581807456816195952135099313858⟩ ⟨false, 0⟩ ⟨false,
  309743128550555307370893299948738494504011428295420178407024388350002412726⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1505_1600 : bothSeg evalE (oGrid.idx 1505) (oGrid.dm 1505) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1505) oGrid.kl oGrid.kr 400 1600 ⟨false,
  309743128550555307370893299948738494504011428295420178407024388350002412726⟩ ⟨false, 0⟩ ⟨false,
  470424430797653031875675372900050991111092329588867708059711539449456135936⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1505_2000 : bothSeg evalE (oGrid.idx 1505) (oGrid.dm 1505) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1505) oGrid.kl oGrid.kr 400 2000 ⟨false,
  470424430797653031875675372900050991111092329588867708059711539449456135936⟩ ⟨false, 0⟩ ⟨false,
  680056280759576453569149084828118621184588580698955537171180392152087499376⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1505_2400 : bothLoop evalE (oGrid.idx 1505) (oGrid.dm 1505) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1505) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  680056280759576453569149084828118621184588580698955537171180392152087499376⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1505 : oGrid.row evalE 1505 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1505_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1505_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1505_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1505_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1505_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1505_2000).1
    (bothLoop_sound b_1505_2400).1))))))

theorem n_row_1505 : nGrid.row evalE 1505 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1505_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1505_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1505_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1505_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1505_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1505_2000).2 (bothLoop_sound b_1505_2400).2))))))

theorem b_1506_0 : bothSeg evalE (oGrid.idx 1506) (oGrid.dm 1506) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1506) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  63989701819971894087305832516460624714993735376404808108735132024551545882⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1506_400 : bothSeg evalE (oGrid.idx 1506) (oGrid.dm 1506) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1506) oGrid.kl oGrid.kr 400 400 ⟨false,
  63989701819971894087305832516460624714993735376404808108735132024551545882⟩ ⟨false, 0⟩ ⟨false,
  135299070726343765736260591185594699085909738201276251715652184138886000490⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1506_800 : bothSeg evalE (oGrid.idx 1506) (oGrid.dm 1506) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1506) oGrid.kl oGrid.kr 400 800 ⟨false,
  135299070726343765736260591185594699085909738201276251715652184138886000490⟩ ⟨false, 0⟩ ⟨false,
  200372363427642652320393609267859603910636427625394857940949307897653116174⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1506_1200 : bothSeg evalE (oGrid.idx 1506) (oGrid.dm 1506) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1506) oGrid.kl oGrid.kr 400 1200 ⟨false,
  200372363427642652320393609267859603910636427625394857940949307897653116174⟩ ⟨false, 0⟩ ⟨false,
  310698273374295448880825343378106822547814667397915127223991979847383158636⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1506_1600 : bothSeg evalE (oGrid.idx 1506) (oGrid.dm 1506) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1506) oGrid.kl oGrid.kr 400 1600 ⟨false,
  310698273374295448880825343378106822547814667397915127223991979847383158636⟩ ⟨false, 0⟩ ⟨false,
  471647805663003031644301595068340113276850857931331543686626861162175719516⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1506_2000 : bothSeg evalE (oGrid.idx 1506) (oGrid.dm 1506) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1506) oGrid.kl oGrid.kr 400 2000 ⟨false,
  471647805663003031644301595068340113276850857931331543686626861162175719516⟩ ⟨false, 0⟩ ⟨false,
  681517347871206474234444746395922798095746411605102506400348575865885573126⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1506_2400 : bothLoop evalE (oGrid.idx 1506) (oGrid.dm 1506) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1506) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  681517347871206474234444746395922798095746411605102506400348575865885573126⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1506 : oGrid.row evalE 1506 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1506_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1506_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1506_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1506_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1506_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1506_2000).1
    (bothLoop_sound b_1506_2400).1))))))

theorem n_row_1506 : nGrid.row evalE 1506 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1506_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1506_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1506_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1506_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1506_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1506_2000).2 (bothLoop_sound b_1506_2400).2))))))

theorem b_1507_0 : bothSeg evalE (oGrid.idx 1507) (oGrid.dm 1507) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1507) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  64484017594070385891962076200264797252360683047352287350718162286796482412⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1507_400 : bothSeg evalE (oGrid.idx 1507) (oGrid.dm 1507) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1507) oGrid.kl oGrid.kr 400 400 ⟨false,
  64484017594070385891962076200264797252360683047352287350718162286796482412⟩ ⟨false, 0⟩ ⟨false,
  135708750859294165925523342721534088718943468739698146446447224253538889254⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1507_800 : bothSeg evalE (oGrid.idx 1507) (oGrid.dm 1507) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1507) oGrid.kl oGrid.kr 400 800 ⟨false,
  135708750859294165925523342721534088718943468739698146446447224253538889254⟩ ⟨false, 0⟩ ⟨false,
  201013659422730425783792919176399672428735582423608079904687719408294614870⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1507_1200 : bothSeg evalE (oGrid.idx 1507) (oGrid.dm 1507) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1507) oGrid.kl oGrid.kr 400 1200 ⟨false,
  201013659422730425783792919176399672428735582423608079904687719408294614870⟩ ⟨false, 0⟩ ⟨false,
  311646089639379695060340863582805320922139482653415250663738897439199389364⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1507_1600 : bothSeg evalE (oGrid.idx 1507) (oGrid.dm 1507) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1507) oGrid.kl oGrid.kr 400 1600 ⟨false,
  311646089639379695060340863582805320922139482653415250663738897439199389364⟩ ⟨false, 0⟩ ⟨false,
  472863864805431493641221497904675861194802778720127409572139094760456238436⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1507_2000 : bothSeg evalE (oGrid.idx 1507) (oGrid.dm 1507) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1507) oGrid.kl oGrid.kr 400 2000 ⟨false,
  472863864805431493641221497904675861194802778720127409572139094760456238436⟩ ⟨false, 0⟩ ⟨false,
  682971130421089646999796481271571171293141638096741767616734416407736454622⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1507_2400 : bothLoop evalE (oGrid.idx 1507) (oGrid.dm 1507) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1507) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  682971130421089646999796481271571171293141638096741767616734416407736454622⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1507 : oGrid.row evalE 1507 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1507_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1507_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1507_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1507_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1507_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1507_2000).1
    (bothLoop_sound b_1507_2400).1))))))

theorem n_row_1507 : nGrid.row evalE 1507 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1507_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1507_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1507_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1507_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1507_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1507_2000).2 (bothLoop_sound b_1507_2400).2))))))

theorem b_1508_0 : bothSeg evalE (oGrid.idx 1508) (oGrid.dm 1508) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1508) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  64974926208031405086358436188958696634675804025521200886235175297788330348⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1508_400 : bothSeg evalE (oGrid.idx 1508) (oGrid.dm 1508) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1508) oGrid.kl oGrid.kr 400 400 ⟨false,
  64974926208031405086358436188958696634675804025521200886235175297788330348⟩ ⟨false, 0⟩ ⟨false,
  136106371974444796600070182027540075881279702996221527531160824946290270406⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1508_800 : bothSeg evalE (oGrid.idx 1508) (oGrid.dm 1508) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1508) oGrid.kl oGrid.kr 400 800 ⟨false,
  136106371974444796600070182027540075881279702996221527531160824946290270406⟩ ⟨false, 0⟩ ⟨false,
  201647454741636039004649100048700572483089611615444934953690527354292814658⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1508_1200 : bothSeg evalE (oGrid.idx 1508) (oGrid.dm 1508) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1508) oGrid.kl oGrid.kr 400 1200 ⟨false,
  201647454741636039004649100048700572483089611615444934953690527354292814658⟩ ⟨false, 0⟩ ⟨false,
  312586384780047310337794664981998652477675736880606175409952247116597423698⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1508_1600 : bothSeg evalE (oGrid.idx 1508) (oGrid.dm 1508) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1508) oGrid.kl oGrid.kr 400 1600 ⟨false,
  312586384780047310337794664981998652477675736880606175409952247116597423698⟩ ⟨false, 0⟩ ⟨false,
  474072415601965303184307369632911355066279748722552247038258259691384980024⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1508_2000 : bothSeg evalE (oGrid.idx 1508) (oGrid.dm 1508) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1508) oGrid.kl oGrid.kr 400 2000 ⟨false,
  474072415601965303184307369632911355066279748722552247038258259691384980024⟩ ⟨false, 0⟩ ⟨false,
  684417435726585570063919295875862135481583809732000029434793764460948765930⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1508_2400 : bothLoop evalE (oGrid.idx 1508) (oGrid.dm 1508) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1508) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  684417435726585570063919295875862135481583809732000029434793764460948765930⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1508 : oGrid.row evalE 1508 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1508_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1508_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1508_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1508_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1508_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1508_2000).1
    (bothLoop_sound b_1508_2400).1))))))

theorem n_row_1508 : nGrid.row evalE 1508 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1508_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1508_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1508_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1508_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1508_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1508_2000).2 (bothLoop_sound b_1508_2400).2))))))

theorem b_1509_0 : bothSeg evalE (oGrid.idx 1509) (oGrid.dm 1509) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1509) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  65462099504209380003603087640193532673336322996687110533975499215871482022⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1509_400 : bothSeg evalE (oGrid.idx 1509) (oGrid.dm 1509) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1509) oGrid.kl oGrid.kr 400 400 ⟨false,
  65462099504209380003603087640193532673336322996687110533975499215871482022⟩ ⟨false, 0⟩ ⟨false,
  136491815794812329177557695858694119714820554343987237947367204133766832056⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1509_800 : bothSeg evalE (oGrid.idx 1509) (oGrid.dm 1509) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1509) oGrid.kl oGrid.kr 400 800 ⟨false,
  136491815794812329177557695858694119714820554343987237947367204133766832056⟩ ⟨false, 0⟩ ⟨false,
  202273536559580441027148643774632823338572045047472297371687207005079984564⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1509_1200 : bothSeg evalE (oGrid.idx 1509) (oGrid.dm 1509) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1509) oGrid.kl oGrid.kr 400 1200 ⟨false,
  202273536559580441027148643774632823338572045047472297371687207005079984564⟩ ⟨false, 0⟩ ⟨false,
  313518945941099225555222845989854131755799906111875170363603156262012610832⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1509_1600 : bothSeg evalE (oGrid.idx 1509) (oGrid.dm 1509) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1509) oGrid.kl oGrid.kr 400 1600 ⟨false,
  313518945941099225555222845989854131755799906111875170363603156262012610832⟩ ⟨false, 0⟩ ⟨false,
  475273245140299722765464728402625127349328394976317587673995557698613105550⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1509_2000 : bothSeg evalE (oGrid.idx 1509) (oGrid.dm 1509) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1509) oGrid.kl oGrid.kr 400 2000 ⟨false,
  475273245140299722765464728402625127349328394976317587673995557698613105550⟩ ⟨false, 0⟩ ⟨false,
  685856050815800921813049727412244663198220529969471507274746150504216197354⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1509_2400 : bothLoop evalE (oGrid.idx 1509) (oGrid.dm 1509) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1509) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  685856050815800921813049727412244663198220529969471507274746150504216197354⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1509 : oGrid.row evalE 1509 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1509_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1509_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1509_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1509_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1509_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1509_2000).1
    (bothLoop_sound b_1509_2400).1))))))

theorem n_row_1509 : nGrid.row evalE 1509 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1509_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1509_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1509_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1509_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1509_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1509_2000).2 (bothLoop_sound b_1509_2400).2))))))

theorem b_1510_0 : bothSeg evalE (oGrid.idx 1510) (oGrid.dm 1510) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1510) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  65945205183763987328994135091600299567964521414938620220283362119224867170⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1510_400 : bothSeg evalE (oGrid.idx 1510) (oGrid.dm 1510) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1510) oGrid.kl oGrid.kr 400 400 ⟨false,
  65945205183763987328994135091600299567964521414938620220283362119224867170⟩ ⟨false, 0⟩ ⟨false,
  136864967270278463492684404611496688857922001555942745788231751130515189504⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1510_800 : bothSeg evalE (oGrid.idx 1510) (oGrid.dm 1510) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1510) oGrid.kl oGrid.kr 400 800 ⟨false,
  136864967270278463492684404611496688857922001555942745788231751130515189504⟩ ⟨false, 0⟩ ⟨false,
  202891696373402597431183872858043382390360490639285694519262190345406916908⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1510_1200 : bothSeg evalE (oGrid.idx 1510) (oGrid.dm 1510) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1510) oGrid.kl oGrid.kr 400 1200 ⟨false,
  202891696373402597431183872858043382390360490639285694519262190345406916908⟩ ⟨false, 0⟩ ⟨false,
  314443564589055276826458269227666239150880879819481256392370951674957736014⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1510_1600 : bothSeg evalE (oGrid.idx 1510) (oGrid.dm 1510) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1510) oGrid.kl oGrid.kr 400 1600 ⟨false,
  314443564589055276826458269227666239150880879819481256392370951674957736014⟩ ⟨false, 0⟩ ⟨false,
  476466144829955460526572463412965675357280197681844331299603454118649945740⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1510_2000 : bothSeg evalE (oGrid.idx 1510) (oGrid.dm 1510) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1510) oGrid.kl oGrid.kr 400 2000 ⟨false,
  476466144829955460526572463412965675357280197681844331299603454118649945740⟩ ⟨false, 0⟩ ⟨false,
  687286767038746449931827581365025275040327055994498615152613603797267415462⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1510_2400 : bothLoop evalE (oGrid.idx 1510) (oGrid.dm 1510) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1510) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  687286767038746449931827581365025275040327055994498615152613603797267415462⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1510 : oGrid.row evalE 1510 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1510_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1510_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1510_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1510_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1510_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1510_2000).1
    (bothLoop_sound b_1510_2400).1))))))

theorem n_row_1510 : nGrid.row evalE 1510 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1510_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1510_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1510_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1510_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1510_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1510_2000).2 (bothLoop_sound b_1510_2400).2))))))

theorem b_1511_0 : bothSeg evalE (oGrid.idx 1511) (oGrid.dm 1511) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1511) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  66423901446995153544543516688769674493028364244425897164609470004689220634⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1511_400 : bothSeg evalE (oGrid.idx 1511) (oGrid.dm 1511) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1511) oGrid.kl oGrid.kr 400 400 ⟨false,
  66423901446995153544543516688769674493028364244425897164609470004689220634⟩ ⟨false, 0⟩ ⟨false,
  137225717523884510732566887542648525569687477420298614593140437553333056356⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1511_800 : bothSeg evalE (oGrid.idx 1511) (oGrid.dm 1511) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1511) oGrid.kl oGrid.kr 400 800 ⟨false,
  137225717523884510732566887542648525569687477420298614593140437553333056356⟩ ⟨false, 0⟩ ⟨false,
  203501724697348861611657901221618270761664221243325155995260316532722702768⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1511_1200 : bothSeg evalE (oGrid.idx 1511) (oGrid.dm 1511) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1511) oGrid.kl oGrid.kr 400 1200 ⟨false,
  203501724697348861611657901221618270761664221243325155995260316532722702768⟩ ⟨false, 0⟩ ⟨false,
  315360031207943341857796528386429205844172480443724248686727733086716638072⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1511_1600 : bothSeg evalE (oGrid.idx 1511) (oGrid.dm 1511) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1511) oGrid.kl oGrid.kr 400 1600 ⟨false,
  315360031207943341857796528386429205844172480443724248686727733086716638072⟩ ⟨false, 0⟩ ⟨false,
  477650905098067636424094310895572413759675496229911140901308959812536526614⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1511_2000 : bothSeg evalE (oGrid.idx 1511) (oGrid.dm 1511) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1511) oGrid.kl oGrid.kr 400 2000 ⟨false,
  477650905098067636424094310895572413759675496229911140901308959812536526614⟩ ⟨false, 0⟩ ⟨false,
  688709374763125858218843891879160280231824764016772478658710986401553146888⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1511_2400 : bothLoop evalE (oGrid.idx 1511) (oGrid.dm 1511) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1511) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  688709374763125858218843891879160280231824764016772478658710986401553146888⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1511 : oGrid.row evalE 1511 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1511_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1511_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1511_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1511_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1511_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1511_2000).1
    (bothLoop_sound b_1511_2400).1))))))

theorem n_row_1511 : nGrid.row evalE 1511 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1511_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1511_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1511_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1511_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1511_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1511_2000).2 (bothLoop_sound b_1511_2400).2))))))

end SandierSerfaty.CertData.Box
