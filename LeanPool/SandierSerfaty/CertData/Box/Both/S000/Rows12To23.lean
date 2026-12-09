/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 12–23

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_12_0 : bothSeg evalE (oGrid.idx 12) (oGrid.dm 12) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 12) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4956459690842413044637502015961002737275685716487156973816154557179812126886⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_12_400 : bothSeg evalE (oGrid.idx 12) (oGrid.dm 12) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 12) oGrid.kl oGrid.kr 400 400 ⟨false,
  4956459690842413044637502015961002737275685716487156973816154557179812126886⟩ ⟨false, 0⟩ ⟨false,
  7960204619494389897095069712440599917627318681619679021281204317448395279786⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_12_800 : bothSeg evalE (oGrid.idx 12) (oGrid.dm 12) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 12) oGrid.kl oGrid.kr 400 800 ⟨false,
  7960204619494389897095069712440599917627318681619679021281204317448395279786⟩ ⟨false, 0⟩ ⟨false,
  9094175196476733775948253586056997249183951785040619314184789742232379817106⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_12_1200 : bothSeg evalE (oGrid.idx 12) (oGrid.dm 12) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 12) oGrid.kl oGrid.kr 400 1200 ⟨false,
  9094175196476733775948253586056997249183951785040619314184789742232379817106⟩ ⟨false, 0⟩ ⟨false,
  9318681332739230907697380869977083297201200441129787424835651556302505537686⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_12_1600 : bothSeg evalE (oGrid.idx 12) (oGrid.dm 12) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 12) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9318681332739230907697380869977083297201200441129787424835651556302505537686⟩ ⟨false, 0⟩ ⟨false,
  9159768311910409891851021688648141998705021664428798309157009742443264651948⟩ ⟨false,
  161797233321952215139447458592454686320207608161389785693236122716357590228⟩ = true := by
  decide +kernel

theorem b_12_2000 : bothSeg evalE (oGrid.idx 12) (oGrid.dm 12) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 12) oGrid.kl oGrid.kr 400 2000 ⟨false,
  9159768311910409891851021688648141998705021664428798309157009742443264651948⟩ ⟨false,
  161797233321952215139447458592454686320207608161389785693236122716357590228⟩ ⟨false,
  9058857638103909798677465152120944065935206222299444097882973130870823438834⟩ ⟨false,
  263069953289025357046740964991676276186982630126273696571805267018991380354⟩ = true := by
  decide +kernel

theorem b_12_2400 : bothLoop evalE (oGrid.idx 12) (oGrid.dm 12) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 12) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  9058857638103909798677465152120944065935206222299444097882973130870823438834⟩ ⟨false,
  263069953289025357046740964991676276186982630126273696571805267018991380354⟩ = true := by
  decide +kernel

theorem o_row_12 : oGrid.row evalE 12 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_12_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_12_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_12_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_12_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_12_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_12_2000).1
    (bothLoop_sound b_12_2400).1))))))

theorem n_row_12 : nGrid.row evalE 12 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_12_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_12_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_12_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_12_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_12_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_12_2000).2 (bothLoop_sound b_12_2400).2))))))

theorem b_13_0 : bothSeg evalE (oGrid.idx 13) (oGrid.dm 13) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 13) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4939272367928683533382239328886714503371951925607125677726149264365485667328⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_13_400 : bothSeg evalE (oGrid.idx 13) (oGrid.dm 13) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 13) oGrid.kl oGrid.kr 400 400 ⟨false,
  4939272367928683533382239328886714503371951925607125677726149264365485667328⟩ ⟨false, 0⟩ ⟨false,
  7933204516071081462140267695934119086372460339079309824622059515411458648290⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_13_800 : bothSeg evalE (oGrid.idx 13) (oGrid.dm 13) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 13) oGrid.kl oGrid.kr 400 800 ⟨false,
  7933204516071081462140267695934119086372460339079309824622059515411458648290⟩ ⟨false, 0⟩ ⟨false,
  9063499269090737379421304631735938828163871882291335189541538827430493050648⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_13_1200 : bothSeg evalE (oGrid.idx 13) (oGrid.dm 13) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 13) oGrid.kl oGrid.kr 400 1200 ⟨false,
  9063499269090737379421304631735938828163871882291335189541538827430493050648⟩ ⟨false, 0⟩ ⟨false,
  9287018167279248524495052982874543407597542903516472684103647459026638750614⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_13_1600 : bothSeg evalE (oGrid.idx 13) (oGrid.dm 13) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 13) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9287018167279248524495052982874543407597542903516472684103647459026638750614⟩ ⟨false, 0⟩ ⟨false,
  9127745169862246904398126357651128934363402378799325447443844346682480632930⟩ ⟨false,
  162097117474617105755747739768854980882218458605022833714739549666567804534⟩ = true := by
  decide +kernel

theorem b_13_2000 : bothSeg evalE (oGrid.idx 13) (oGrid.dm 13) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 13) oGrid.kl oGrid.kr 400 2000 ⟨false,
  9127745169862246904398126357651128934363402378799325447443844346682480632930⟩ ⟨false,
  162097117474617105755747739768854980882218458605022833714739549666567804534⟩ ⟨false,
  9027396892337815079259269886464676449837169235333440316773347776949303842020⟩ ⟨false,
  262815570094901355273258578119246241032445633941722574227075388190543890528⟩ = true := by
  decide +kernel

theorem b_13_2400 : bothLoop evalE (oGrid.idx 13) (oGrid.dm 13) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 13) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  9027396892337815079259269886464676449837169235333440316773347776949303842020⟩ ⟨false,
  262815570094901355273258578119246241032445633941722574227075388190543890528⟩ = true := by
  decide +kernel

theorem o_row_13 : oGrid.row evalE 13 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_13_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_13_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_13_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_13_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_13_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_13_2000).1
    (bothLoop_sound b_13_2400).1))))))

theorem n_row_13 : nGrid.row evalE 13 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_13_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_13_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_13_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_13_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_13_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_13_2000).2 (bothLoop_sound b_13_2400).2))))))

theorem b_14_0 : bothSeg evalE (oGrid.idx 14) (oGrid.dm 14) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 14) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4922135219763956670851765065012202302942194948655568700056912439384419257604⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_14_400 : bothSeg evalE (oGrid.idx 14) (oGrid.dm 14) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 14) oGrid.kl oGrid.kr 400 400 ⟨false,
  4922135219763956670851765065012202302942194948655568700056912439384419257604⟩ ⟨false, 0⟩ ⟨false,
  7906277441592915398113450687517961184285204445513871753273097241950733692932⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_14_800 : bothSeg evalE (oGrid.idx 14) (oGrid.dm 14) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 14) oGrid.kl oGrid.kr 400 800 ⟨false,
  7906277441592915398113450687517961184285204445513871753273097241950733692932⟩ ⟨false, 0⟩ ⟨false,
  9032902492709398231873072289929204329346756346156383296110622977199346625202⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_14_1200 : bothSeg evalE (oGrid.idx 14) (oGrid.dm 14) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 14) oGrid.kl oGrid.kr 400 1200 ⟨false,
  9032902492709398231873072289929204329346756346156383296110622977199346625202⟩ ⟨false, 0⟩ ⟨false,
  9255435640271479118930398437098794161244912259779162545375079338835050614596⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_14_1600 : bothSeg evalE (oGrid.idx 14) (oGrid.dm 14) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 14) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9255435640271479118930398437098794161244912259779162545375079338835050614596⟩ ⟨false, 0⟩ ⟨false,
  9095805220151593500912547708561097035918809575581324273284020147323891593582⟩ ⟨false,
  162394566414551594393368799818982665239061730717879713595379548616734637598⟩ = true := by
  decide +kernel

theorem b_14_2000 : bothSeg evalE (oGrid.idx 14) (oGrid.dm 14) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 14) oGrid.kl oGrid.kr 400 2000 ⟨false,
  9095805220151593500912547708561097035918809575581324273284020147323891593582⟩ ⟨false,
  162394566414551594393368799818982665239061730717879713595379548616734637598⟩ ⟨false,
  8996017081734203992199630715923070962010391882169706642950690048341131134924⟩ ⟨false,
  262561112461748416594045620654956725566316990250213327319147229613096430542⟩ = true := by
  decide +kernel

theorem b_14_2400 : bothLoop evalE (oGrid.idx 14) (oGrid.dm 14) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 14) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8996017081734203992199630715923070962010391882169706642950690048341131134924⟩ ⟨false,
  262561112461748416594045620654956725566316990250213327319147229613096430542⟩ = true := by
  decide +kernel

theorem o_row_14 : oGrid.row evalE 14 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_14_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_14_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_14_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_14_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_14_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_14_2000).1
    (bothLoop_sound b_14_2400).1))))))

theorem n_row_14 : nGrid.row evalE 14 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_14_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_14_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_14_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_14_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_14_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_14_2000).2 (bothLoop_sound b_14_2400).2))))))

theorem b_15_0 : bothSeg evalE (oGrid.idx 15) (oGrid.dm 15) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 15) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4905048114945473735927273161429846686572195055752834011922102641523571541962⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_15_400 : bothSeg evalE (oGrid.idx 15) (oGrid.dm 15) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 15) oGrid.kl oGrid.kr 400 400 ⟨false,
  4905048114945473735927273161429846686572195055752834011922102641523571541962⟩ ⟨false, 0⟩ ⟨false,
  7879423210179949558520341793635597791516663638741088221854718632829922625242⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_15_800 : bothSeg evalE (oGrid.idx 15) (oGrid.dm 15) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 15) oGrid.kl oGrid.kr 400 800 ⟨false,
  7879423210179949558520341793635597791516663638741088221854718632829922625242⟩ ⟨false, 0⟩ ⟨false,
  9002384685022012300627427042839498783168411672094571424194002205559998994076⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_15_1200 : bothSeg evalE (oGrid.idx 15) (oGrid.dm 15) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 15) oGrid.kl oGrid.kr 400 1200 ⟨false,
  9002384685022012300627427042839498783168411672094571424194002205559998994076⟩ ⟨false, 0⟩ ⟨false,
  9223933623022461536740115572420645909207240422425411753146954235495266858974⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_15_1600 : bothSeg evalE (oGrid.idx 15) (oGrid.dm 15) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 15) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9223933623022461536740115572420645909207240422425411753146954235495266858974⟩ ⟨false, 0⟩ ⟨false,
  9063948404836294713377558742782461158764657905626128814517730340651700158540⟩ ⟨false,
  162690600561305752909114480181823720618192334931668483209946819729505865322⟩ = true := by
  decide +kernel

theorem b_15_2000 : bothSeg evalE (oGrid.idx 15) (oGrid.dm 15) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 15) oGrid.kl oGrid.kr 400 2000 ⟨false,
  9063948404836294713377558742782461158764657905626128814517730340651700158540⟩ ⟨false,
  162690600561305752909114480181823720618192334931668483209946819729505865322⟩ ⟨false,
  8964718140998780246398813292020057992338318654576089618660785389389899895326⟩ ⟨false,
  262307446874208138042011840051827665050526569002470298581381277356610431318⟩ = true := by
  decide +kernel

theorem b_15_2400 : bothLoop evalE (oGrid.idx 15) (oGrid.dm 15) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 15) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8964718140998780246398813292020057992338318654576089618660785389389899895326⟩ ⟨false,
  262307446874208138042011840051827665050526569002470298581381277356610431318⟩ = true := by
  decide +kernel

theorem o_row_15 : oGrid.row evalE 15 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_15_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_15_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_15_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_15_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_15_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_15_2000).1
    (bothLoop_sound b_15_2400).1))))))

theorem n_row_15 : nGrid.row evalE 15 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_15_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_15_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_15_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_15_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_15_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_15_2000).2 (bothLoop_sound b_15_2400).2))))))

theorem b_16_0 : bothSeg evalE (oGrid.idx 16) (oGrid.dm 16) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 16) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4888010866871844503992452880006616528594942164549481547355649616448771335494⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_16_400 : bothSeg evalE (oGrid.idx 16) (oGrid.dm 16) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 16) oGrid.kl oGrid.kr 400 400 ⟨false,
  4888010866871844503992452880006616528594942164549481547355649616448771335494⟩ ⟨false, 0⟩ ⟨false,
  7852641791385439587619041107187627095739369473924284992971650504206665592780⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_16_800 : bothSeg evalE (oGrid.idx 16) (oGrid.dm 16) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 16) oGrid.kl oGrid.kr 400 800 ⟨false,
  7852641791385439587619041107187627095739369473924284992971650504206665592780⟩ ⟨false, 0⟩ ⟨false,
  8971945803714247472055486794414262376995035034436981975920775102032682851786⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_16_1200 : bothSeg evalE (oGrid.idx 16) (oGrid.dm 16) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 16) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8971945803714247472055486794414262376995035034436981975920775102032682851786⟩ ⟨false, 0⟩ ⟨false,
  9192512022106226426046519809083936729394733911835773820914202546316245412964⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_16_1600 : bothSeg evalE (oGrid.idx 16) (oGrid.dm 16) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 16) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9192512022106226426046519809083936729394733911835773820914202546316245412964⟩ ⟨false, 0⟩ ⟨false,
  9032174541878469899404215711853522474515024673934610773469854388369305755916⟩ ⟨false,
  162984488253957771295243685457621850462546747227366829583751197721717867348⟩ = true := by
  decide +kernel

theorem b_16_2000 : bothSeg evalE (oGrid.idx 16) (oGrid.dm 16) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 16) oGrid.kl oGrid.kr 400 2000 ⟨false,
  9032174541878469899404215711853522474515024673934610773469854388369305755916⟩ ⟨false,
  162984488253957771295243685457621850462546747227366829583751197721717867348⟩ ⟨false,
  8933499881346483380008821225111885093739470036179763650794413342219321994406⟩ ⟨false,
  262053947326765993823959898890555574113008110711336508715450836939396549302⟩ = true := by
  decide +kernel

theorem b_16_2400 : bothLoop evalE (oGrid.idx 16) (oGrid.dm 16) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 16) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8933499881346483380008821225111885093739470036179763650794413342219321994406⟩ ⟨false,
  262053947326765993823959898890555574113008110711336508715450836939396549302⟩ = true := by
  decide +kernel

theorem o_row_16 : oGrid.row evalE 16 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_16_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_16_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_16_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_16_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_16_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_16_2000).1
    (bothLoop_sound b_16_2400).1))))))

theorem n_row_16 : nGrid.row evalE 16 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_16_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_16_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_16_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_16_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_16_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_16_2000).2 (bothLoop_sound b_16_2400).2))))))

theorem b_17_0 : bothSeg evalE (oGrid.idx 17) (oGrid.dm 17) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 17) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4871023387557672356090206516294434185026688726319475641244899645932491310108⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_17_400 : bothSeg evalE (oGrid.idx 17) (oGrid.dm 17) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 17) oGrid.kl oGrid.kr 400 400 ⟨false,
  4871023387557672356090206516294434185026688726319475641244899645932491310108⟩ ⟨false, 0⟩ ⟨false,
  7825932797943826121533296588764458906588725425995510695203806943609076813072⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_17_800 : bothSeg evalE (oGrid.idx 17) (oGrid.dm 17) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 17) oGrid.kl oGrid.kr 400 800 ⟨false,
  7825932797943826121533296588764458906588725425995510695203806943609076813072⟩ ⟨false, 0⟩ ⟨false,
  8941585495453305799307688192680576608936780627910630133385489283316865793374⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_17_1200 : bothSeg evalE (oGrid.idx 17) (oGrid.dm 17) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 17) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8941585495453305799307688192680576608936780627910630133385489283316865793374⟩ ⟨false, 0⟩ ⟨false,
  9161170524960161870211579220258022405285159500007680852658762313400869329504⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_17_1600 : bothSeg evalE (oGrid.idx 17) (oGrid.dm 17) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 17) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9161170524960161870211579220258022405285159500007680852658762313400869329504⟩ ⟨false, 0⟩ ⟨false,
  9000483203223562088256590208452438469359048382990886606804526598539164454220⟩ ⟨false,
  163276348642795826837800076473867021322325957514368505467134860317312913302⟩ = true := by
  decide +kernel

theorem b_17_2000 : bothSeg evalE (oGrid.idx 17) (oGrid.dm 17) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 17) oGrid.kl oGrid.kr 400 2000 ⟨false,
  9000483203223562088256590208452438469359048382990886606804526598539164454220⟩ ⟨false,
  163276348642795826837800076473867021322325957514368505467134860317312913302⟩ ⟨false,
  8902361822408178899783126312822406567252168571634784076273674968939476087646⟩ ⟨false,
  261800721702303228480029537109063855287696204662255518370561038359083492990⟩ = true := by
  decide +kernel

theorem b_17_2400 : bothLoop evalE (oGrid.idx 17) (oGrid.dm 17) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 17) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8902361822408178899783126312822406567252168571634784076273674968939476087646⟩ ⟨false,
  261800721702303228480029537109063855287696204662255518370561038359083492990⟩ = true := by
  decide +kernel

theorem o_row_17 : oGrid.row evalE 17 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_17_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_17_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_17_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_17_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_17_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_17_2000).1
    (bothLoop_sound b_17_2400).1))))))

theorem n_row_17 : nGrid.row evalE 17 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_17_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_17_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_17_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_17_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_17_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_17_2000).2 (bothLoop_sound b_17_2400).2))))))

theorem b_18_0 : bothSeg evalE (oGrid.idx 18) (oGrid.dm 18) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 18) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4854085557943940841172424062506884236027088173252408231033548757415852194946⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_18_400 : bothSeg evalE (oGrid.idx 18) (oGrid.dm 18) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 18) oGrid.kl oGrid.kr 400 400 ⟨false,
  4854085557943940841172424062506884236027088173252408231033548757415852194946⟩ ⟨false, 0⟩ ⟨false,
  7799296184135212739751570173157390810965631698089834166780410949215850512068⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_18_800 : bothSeg evalE (oGrid.idx 18) (oGrid.dm 18) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 18) oGrid.kl oGrid.kr 400 800 ⟨false,
  7799296184135212739751570173157390810965631698089834166780410949215850512068⟩ ⟨false, 0⟩ ⟨false,
  8911303712072554392682158295416742760487150114219859066550186745949960659114⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_18_1200 : bothSeg evalE (oGrid.idx 18) (oGrid.dm 18) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 18) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8911303712072554392682158295416742760487150114219859066550186745949960659114⟩ ⟨false, 0⟩ ⟨false,
  9129909066188284928911619817899824377808994346051671577931131795051143295832⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_18_1600 : bothSeg evalE (oGrid.idx 18) (oGrid.dm 18) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 18) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9129909066188284928911619817899824377808994346051671577931131795051143295832⟩ ⟨false, 0⟩ ⟨false,
  8968874471877913208947089131864651051132701256768847236194025632809632625042⟩ ⟨false,
  163566688138681403298181354527506210379792714586351457637158057523577084102⟩ = true := by
  decide +kernel

theorem b_18_2000 : bothSeg evalE (oGrid.idx 18) (oGrid.dm 18) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 18) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8968874471877913208947089131864651051132701256768847236194025632809632625042⟩ ⟨false,
  163566688138681403298181354527506210379792714586351457637158057523577084102⟩ ⟨false,
  8871304132893222668091417212011082854224278477011872027863292760317027241298⟩ ⟨false,
  261548209617251115679204367699138747889035539373002573536648586026469732670⟩ = true := by
  decide +kernel

theorem b_18_2400 : bothLoop evalE (oGrid.idx 18) (oGrid.dm 18) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 18) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8871304132893222668091417212011082854224278477011872027863292760317027241298⟩ ⟨false,
  261548209617251115679204367699138747889035539373002573536648586026469732670⟩ = true := by
  decide +kernel

theorem o_row_18 : oGrid.row evalE 18 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_18_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_18_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_18_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_18_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_18_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_18_2000).1
    (bothLoop_sound b_18_2400).1))))))

theorem n_row_18 : nGrid.row evalE 18 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_18_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_18_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_18_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_18_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_18_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_18_2000).2 (bothLoop_sound b_18_2400).2))))))

theorem b_19_0 : bothSeg evalE (oGrid.idx 19) (oGrid.dm 19) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 19) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4837197150308207915440765781335140311496275138551523480836157593722388938494⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_19_400 : bothSeg evalE (oGrid.idx 19) (oGrid.dm 19) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 19) oGrid.kl oGrid.kr 400 400 ⟨false,
  4837197150308207915440765781335140311496275138551523480836157593722388938494⟩ ⟨false, 0⟩ ⟨false,
  7772731782356789137518208021322854829405235403645006798830258420692816514744⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_19_800 : bothSeg evalE (oGrid.idx 19) (oGrid.dm 19) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 19) oGrid.kl oGrid.kr 400 800 ⟨false,
  7772731782356789137518208021322854829405235403645006798830258420692816514744⟩ ⟨false, 0⟩ ⟨false,
  8881100278306081358968749373060033267822289945890017639743154867514537850318⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_19_1200 : bothSeg evalE (oGrid.idx 19) (oGrid.dm 19) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 19) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8881100278306081358968749373060033267822289945890017639743154867514537850318⟩ ⟨false, 0⟩ ⟨false,
  9098727493357866048036495148611838340310758149450584575764193483943877031104⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_19_1600 : bothSeg evalE (oGrid.idx 19) (oGrid.dm 19) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 19) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9098727493357866048036495148611838340310758149450584575764193483943877031104⟩ ⟨false, 0⟩ ⟨false,
  8937348049530729105756413356225996666417460311181342792535907075517898500526⟩ ⟨false,
  163855504773235444091587499332774379469825622477960564501482468076584217618⟩ = true := by
  decide +kernel

theorem b_19_2000 : bothSeg evalE (oGrid.idx 19) (oGrid.dm 19) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 19) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8937348049530729105756413356225996666417460311181342792535907075517898500526⟩ ⟨false,
  163855504773235444091587499332774379469825622477960564501482468076584217618⟩ ⟨false,
  8840326497850595231338428205130681418853356215881234310056607211766644130154⟩ ⟨false,
  261296417786351775089967350271673110295054804988472421396753507103352629506⟩ = true := by
  decide +kernel

theorem b_19_2400 : bothLoop evalE (oGrid.idx 19) (oGrid.dm 19) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 19) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8840326497850595231338428205130681418853356215881234310056607211766644130154⟩ ⟨false,
  261296417786351775089967350271673110295054804988472421396753507103352629506⟩ = true := by
  decide +kernel

theorem o_row_19 : oGrid.row evalE 19 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_19_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_19_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_19_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_19_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_19_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_19_2000).1
    (bothLoop_sound b_19_2400).1))))))

theorem n_row_19 : nGrid.row evalE 19 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_19_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_19_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_19_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_19_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_19_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_19_2000).2 (bothLoop_sound b_19_2400).2))))))

theorem b_20_0 : bothSeg evalE (oGrid.idx 20) (oGrid.dm 20) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 20) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4820358081202691096356012057846763043288773283886995008678536598359416616110⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_20_400 : bothSeg evalE (oGrid.idx 20) (oGrid.dm 20) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 20) oGrid.kl oGrid.kr 400 400 ⟨false,
  4820358081202691096356012057846763043288773283886995008678536598359416616110⟩ ⟨false, 0⟩ ⟨false,
  7746239367284303990839977316602276011781810073731561506741637237993280658724⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_20_800 : bothSeg evalE (oGrid.idx 20) (oGrid.dm 20) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 20) oGrid.kl oGrid.kr 400 800 ⟨false,
  7746239367284303990839977316602276011781810073731561506741637237993280658724⟩ ⟨false, 0⟩ ⟨false,
  8850974994846642294326607863514773560959574045579883984218003337458348983336⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_20_1200 : bothSeg evalE (oGrid.idx 20) (oGrid.dm 20) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 20) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8850974994846642294326607863514773560959574045579883984218003337458348983336⟩ ⟨false, 0⟩ ⟨false,
  9067625592151342311551629024808510282787865227141710957532802971495636246620⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_20_1600 : bothSeg evalE (oGrid.idx 20) (oGrid.dm 20) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 20) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9067625592151342311551629024808510282787865227141710957532802971495636246620⟩ ⟨false, 0⟩ ⟨false,
  8905903672540016835096860493736754072481126919202734873716344753090082882094⟩ ⟨false,
  164141880250283599039578968400664718227889257064168619805621719611846625338⟩ = true := by
  decide +kernel

theorem b_20_2000 : bothSeg evalE (oGrid.idx 20) (oGrid.dm 20) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 20) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8905903672540016835096860493736754072481126919202734873716344753090082882094⟩ ⟨false,
  164141880250283599039578968400664718227889257064168619805621719611846625338⟩ ⟨false,
  8809428625267930182865525621256625968259306342549684038068611029771099447262⟩ ⟨false,
  261044413048843470126443277692241034223064770020452902434567041932558808012⟩ = true := by
  decide +kernel

theorem b_20_2400 : bothLoop evalE (oGrid.idx 20) (oGrid.dm 20) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 20) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8809428625267930182865525621256625968259306342549684038068611029771099447262⟩ ⟨false,
  261044413048843470126443277692241034223064770020452902434567041932558808012⟩ = true := by
  decide +kernel

theorem o_row_20 : oGrid.row evalE 20 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_20_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_20_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_20_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_20_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_20_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_20_2000).1
    (bothLoop_sound b_20_2400).1))))))

theorem n_row_20 : nGrid.row evalE 20 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_20_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_20_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_20_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_20_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_20_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_20_2000).2 (bothLoop_sound b_20_2400).2))))))

theorem b_21_0 : bothSeg evalE (oGrid.idx 21) (oGrid.dm 21) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 21) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4803568165072789367819460427542336225555298634877790997767993879323128875856⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_21_400 : bothSeg evalE (oGrid.idx 21) (oGrid.dm 21) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 21) oGrid.kl oGrid.kr 400 400 ⟨false,
  4803568165072789367819460427542336225555298634877790997767993879323128875856⟩ ⟨false, 0⟩ ⟨false,
  7719818746485556297964179814886362820144658962881107889753105772020794541402⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_21_800 : bothSeg evalE (oGrid.idx 21) (oGrid.dm 21) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 21) oGrid.kl oGrid.kr 400 800 ⟨false,
  7719818746485556297964179814886362820144658962881107889753105772020794541402⟩ ⟨false, 0⟩ ⟨false,
  8820927655147851675858767648760933986361692625362125704122298396598012808892⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_21_1200 : bothSeg evalE (oGrid.idx 21) (oGrid.dm 21) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 21) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8820927655147851675858767648760933986361692625362125704122298396598012808892⟩ ⟨false, 0⟩ ⟨false,
  9036603191176043926005867180593674239901104689314128111104638623211738055050⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_21_1600 : bothSeg evalE (oGrid.idx 21) (oGrid.dm 21) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 21) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9036603191176043926005867180593674239901104689314128111104638623211738055050⟩ ⟨false, 0⟩ ⟨false,
  8874541362801191554379874843721741025948986706713834558364653201371118944370⟩ ⟨false,
  164425995726718823959956588701855220935350916872355755001328432037953972022⟩ = true := by
  decide +kernel

theorem b_21_2000 : bothSeg evalE (oGrid.idx 21) (oGrid.dm 21) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 21) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8874541362801191554379874843721741025948986706713834558364653201371118944370⟩ ⟨false,
  164425995726718823959956588701855220935350916872355755001328432037953972022⟩ ⟨false,
  8778610587691228398548506833840099072852071590448322800125605754714153238228⟩ ⟨false,
  260792409059678147792737259687467778159756524096229631876016981891080173652⟩ = true := by
  decide +kernel

theorem b_21_2400 : bothLoop evalE (oGrid.idx 21) (oGrid.dm 21) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 21) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8778610587691228398548506833840099072852071590448322800125605754714153238228⟩ ⟨false,
  260792409059678147792737259687467778159756524096229631876016981891080173652⟩ = true := by
  decide +kernel

theorem o_row_21 : oGrid.row evalE 21 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_21_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_21_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_21_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_21_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_21_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_21_2000).1
    (bothLoop_sound b_21_2400).1))))))

theorem n_row_21 : nGrid.row evalE 21 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_21_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_21_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_21_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_21_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_21_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_21_2000).2 (bothLoop_sound b_21_2400).2))))))

theorem b_22_0 : bothSeg evalE (oGrid.idx 22) (oGrid.dm 22) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 22) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4786827416715174810435611060634289872196707626944375006893154845113717329560⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_22_400 : bothSeg evalE (oGrid.idx 22) (oGrid.dm 22) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 22) oGrid.kl oGrid.kr 400 400 ⟨false,
  4786827416715174810435611060634289872196707626944375006893154845113717329560⟩ ⟨false, 0⟩ ⟨false,
  7693469954016837638818614070756432589710273526003605946139933545942634256924⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_22_800 : bothSeg evalE (oGrid.idx 22) (oGrid.dm 22) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 22) oGrid.kl oGrid.kr 400 800 ⟨false,
  7693469954016837638818614070756432589710273526003605946139933545942634256924⟩ ⟨false, 0⟩ ⟨false,
  8790958305183455778997946609662949703754534605862951946535732223526433244738⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_22_1200 : bothSeg evalE (oGrid.idx 22) (oGrid.dm 22) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 22) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8790958305183455778997946609662949703754534605862951946535732223526433244738⟩ ⟨false, 0⟩ ⟨false,
  9005660306268676222391143101181248630605066830832166225685023615219918865704⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_22_1600 : bothSeg evalE (oGrid.idx 22) (oGrid.dm 22) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 22) oGrid.kl oGrid.kr 400 1600 ⟨false,
  9005660306268676222391143101181248630605066830832166225685023615219918865704⟩ ⟨false, 0⟩ ⟨false,
  8843260959882750105888113243687119452365671294869098392285396143810238800754⟩ ⟨false,
  164709926907042947749359904385120782342936507720128881543174032244026187016⟩ = true := by
  decide +kernel

theorem b_22_2000 : bothSeg evalE (oGrid.idx 22) (oGrid.dm 22) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 22) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8843260959882750105888113243687119452365671294869098392285396143810238800754⟩ ⟨false,
  164709926907042947749359904385120782342936507720128881543174032244026187016⟩ ⟨false,
  8747872186802800684074561754471506281053403315393424902438050696077412633882⟩ ⟨false,
  260542376146792535674364625665588476051989705197160177661154891300016304586⟩ = true := by
  decide +kernel

theorem b_22_2400 : bothLoop evalE (oGrid.idx 22) (oGrid.dm 22) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 22) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8747872186802800684074561754471506281053403315393424902438050696077412633882⟩ ⟨false,
  260542376146792535674364625665588476051989705197160177661154891300016304586⟩ = true := by
  decide +kernel

theorem o_row_22 : oGrid.row evalE 22 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_22_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_22_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_22_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_22_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_22_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_22_2000).1
    (bothLoop_sound b_22_2400).1))))))

theorem n_row_22 : nGrid.row evalE 22 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_22_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_22_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_22_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_22_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_22_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_22_2000).2 (bothLoop_sound b_22_2400).2))))))

theorem b_23_0 : bothSeg evalE (oGrid.idx 23) (oGrid.dm 23) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 23) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4770135522224077586365547860723232471071131068813939881797073516395648697842⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_23_400 : bothSeg evalE (oGrid.idx 23) (oGrid.dm 23) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 23) oGrid.kl oGrid.kr 400 400 ⟨false,
  4770135522224077586365547860723232471071131068813939881797073516395648697842⟩ ⟨false, 0⟩ ⟨false,
  7667192527936375451346848353225127348583577867315198444550930693348554017454⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_23_800 : bothSeg evalE (oGrid.idx 23) (oGrid.dm 23) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 23) oGrid.kl oGrid.kr 400 800 ⟨false,
  7667192527936375451346848353225127348583577867315198444550930693348554017454⟩ ⟨false, 0⟩ ⟨false,
  8761066508023495952581980251274909938942130269347929414557865499434433588620⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_23_1200 : bothSeg evalE (oGrid.idx 23) (oGrid.dm 23) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 23) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8761066508023495952581980251274909938942130269347929414557865499434433588620⟩ ⟨false, 0⟩ ⟨false,
  8974796530485204442601340621458283768254293965694835315458464469290887432432⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_23_1600 : bothSeg evalE (oGrid.idx 23) (oGrid.dm 23) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 23) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8974796530485204442601340621458283768254293965694835315458464469290887432432⟩ ⟨false, 0⟩ ⟨false,
  8812062181558388013141245313206985075559082415726409706764152865527063787384⟩ ⟨false,
  164991257548583512877201223997111195374344564542437510207717133428553663186⟩ = true := by
  decide +kernel

theorem b_23_2000 : bothSeg evalE (oGrid.idx 23) (oGrid.dm 23) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 23) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8812062181558388013141245313206985075559082415726409706764152865527063787384⟩ ⟨false,
  164991257548583512877201223997111195374344564542437510207717133428553663186⟩ ⟨false,
  8717213091221445487269368090204621435416726587954367974958966904164152613658⟩ ⟨false,
  260292100197719310750608436747514059858401469556860415141613715055679435826⟩ = true := by
  decide +kernel

theorem b_23_2400 : bothLoop evalE (oGrid.idx 23) (oGrid.dm 23) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 23) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8717213091221445487269368090204621435416726587954367974958966904164152613658⟩ ⟨false,
  260292100197719310750608436747514059858401469556860415141613715055679435826⟩ = true := by
  decide +kernel

theorem o_row_23 : oGrid.row evalE 23 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_23_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_23_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_23_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_23_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_23_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_23_2000).1
    (bothLoop_sound b_23_2400).1))))))

theorem n_row_23 : nGrid.row evalE 23 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_23_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_23_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_23_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_23_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_23_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_23_2000).2 (bothLoop_sound b_23_2400).2))))))

end SandierSerfaty.CertData.Box
