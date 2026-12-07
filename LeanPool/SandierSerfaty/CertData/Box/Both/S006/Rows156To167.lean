/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 156–167

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_156_0 : bothSeg evalE (oGrid.idx 156) (oGrid.dm 156) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 156) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2936718070050867055190418463099103379739434422476918399679138854842291732890⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_156_400 : bothSeg evalE (oGrid.idx 156) (oGrid.dm 156) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 156) oGrid.kl oGrid.kr 400 400 ⟨false,
  2936718070050867055190418463099103379739434422476918399679138854842291732890⟩ ⟨false, 0⟩ ⟨false,
  4747132678426400220325248021270558139997940816052700198755831584983577920918⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_156_800 : bothSeg evalE (oGrid.idx 156) (oGrid.dm 156) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 156) oGrid.kl oGrid.kr 400 800 ⟨false,
  4747132678426400220325248021270558139997940816052700198755831584983577920918⟩ ⟨false, 0⟩ ⟨false,
  5416692376533292820673749847579530613237676296639763533902736071467749563002⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_156_1200 : bothSeg evalE (oGrid.idx 156) (oGrid.dm 156) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 156) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5416692376533292820673749847579530613237676296639763533902736071467749563002⟩ ⟨false, 0⟩ ⟨false,
  5507252032236499512245925773271083531967653425874474132341904284946824880530⟩ ⟨false,
  9782949910607547965749474474951079611634362143793257132098933065649250990⟩ = true := by
  decide +kernel

theorem b_156_1600 : bothSeg evalE (oGrid.idx 156) (oGrid.dm 156) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 156) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5507252032236499512245925773271083531967653425874474132341904284946824880530⟩ ⟨false,
  9782949910607547965749474474951079611634362143793257132098933065649250990⟩ ⟨false,
  5328749881553295594903579114260461899504375531988048450729161310826333879054⟩ ⟨false,
  188581616274873649816027603174384978810904444692466413311455519372985382120⟩ = true := by
  decide +kernel

theorem b_156_2000 : bothSeg evalE (oGrid.idx 156) (oGrid.dm 156) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 156) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5328749881553295594903579114260461899504375531988048450729161310826333879054⟩ ⟨false,
  188581616274873649816027603174384978810904444692466413311455519372985382120⟩ ⟨false,
  5285546810412715459845953900270742353781053204804207993354190986268235100086⟩ ⟨false,
  232574604253376797722531795172637859717013373273159355120666484366077843898⟩ = true := by
  decide +kernel

theorem b_156_2400 : bothLoop evalE (oGrid.idx 156) (oGrid.dm 156) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 156) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5285546810412715459845953900270742353781053204804207993354190986268235100086⟩ ⟨false,
  232574604253376797722531795172637859717013373273159355120666484366077843898⟩ = true := by
  decide +kernel

theorem o_row_156 : oGrid.row evalE 156 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_156_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_156_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_156_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_156_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_156_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_156_2000).1
    (bothLoop_sound b_156_2400).1))))))

theorem n_row_156 : nGrid.row evalE 156 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_156_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_156_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_156_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_156_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_156_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_156_2000).2 (bothLoop_sound b_156_2400).2))))))

theorem b_157_0 : bothSeg evalE (oGrid.idx 157) (oGrid.dm 157) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 157) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2925505433738808957863264952442986653728336194911219761560165881699806698908⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_157_400 : bothSeg evalE (oGrid.idx 157) (oGrid.dm 157) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 157) oGrid.kl oGrid.kr 400 400 ⟨false,
  2925505433738808957863264952442986653728336194911219761560165881699806698908⟩ ⟨false, 0⟩ ⟨false,
  4729067406204810224606029091307976445434482993079657098673300063403300400154⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_157_800 : bothSeg evalE (oGrid.idx 157) (oGrid.dm 157) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 157) oGrid.kl oGrid.kr 400 800 ⟨false,
  4729067406204810224606029091307976445434482993079657098673300063403300400154⟩ ⟨false, 0⟩ ⟨false,
  5395865139675824888923218305671136195386084941599831590317822640262596616834⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_157_1200 : bothSeg evalE (oGrid.idx 157) (oGrid.dm 157) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 157) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5395865139675824888923218305671136195386084941599831590317822640262596616834⟩ ⟨false, 0⟩ ⟨false,
  5485402431260105314216102368768215561339314249173438557970747011450189847310⟩ ⟨false,
  10103920685723443659945832734418903912856931613637521192988649292016471272⟩ = true := by
  decide +kernel

theorem b_157_1600 : bothSeg evalE (oGrid.idx 157) (oGrid.dm 157) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 157) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5485402431260105314216102368768215561339314249173438557970747011450189847310⟩ ⟨false,
  10103920685723443659945832734418903912856931613637521192988649292016471272⟩ ⟨false,
  5307132742177048003175669904478656514947400350947048537532174406581618847446⟩ ⟨false,
  188671183092468434432425223377993583459726039052774706397296657531085530734⟩ = true := by
  decide +kernel

theorem b_157_2000 : bothSeg evalE (oGrid.idx 157) (oGrid.dm 157) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 157) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5307132742177048003175669904478656514947400350947048537532174406581618847446⟩ ⟨false,
  188671183092468434432425223377993583459726039052774706397296657531085530734⟩ ⟨false,
  5264186593572858647107580706928621189340246768525180688222727144861410831506⟩ ⟨false,
  232409048711051563495898831337846781414520633935071077722820824860913494498⟩ = true := by
  decide +kernel

theorem b_157_2400 : bothLoop evalE (oGrid.idx 157) (oGrid.dm 157) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 157) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5264186593572858647107580706928621189340246768525180688222727144861410831506⟩ ⟨false,
  232409048711051563495898831337846781414520633935071077722820824860913494498⟩ = true := by
  decide +kernel

theorem o_row_157 : oGrid.row evalE 157 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_157_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_157_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_157_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_157_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_157_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_157_2000).1
    (bothLoop_sound b_157_2400).1))))))

theorem n_row_157 : nGrid.row evalE 157 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_157_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_157_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_157_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_157_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_157_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_157_2000).2 (bothLoop_sound b_157_2400).2))))))

theorem b_158_0 : bothSeg evalE (oGrid.idx 158) (oGrid.dm 158) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 158) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2914326708377151151426183995547171410210234705906754802563263226874898079282⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_158_400 : bothSeg evalE (oGrid.idx 158) (oGrid.dm 158) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 158) oGrid.kl oGrid.kr 400 400 ⟨false,
  2914326708377151151426183995547171410210234705906754802563263226874898079282⟩ ⟨false, 0⟩ ⟨false,
  4711054281213485782327582883620329174906395703395708853684084568728548893100⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_158_800 : bothSeg evalE (oGrid.idx 158) (oGrid.dm 158) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 158) oGrid.kl oGrid.kr 400 800 ⟨false,
  4711054281213485782327582883620329174906395703395708853684084568728548893100⟩ ⟨false, 0⟩ ⟨false,
  5375096415173086312931916950878232325288039949935190251733760950753673097538⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_158_1200 : bothSeg evalE (oGrid.idx 158) (oGrid.dm 158) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 158) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5375096415173086312931916950878232325288039949935190251733760950753673097538⟩ ⟨false, 0⟩ ⟨false,
  5463609885207755392339097616326259621299106660743185633406690426430633092186⟩ ⟨false,
  10428880946075230779953318830304183945102006812964975518260765159187395740⟩ = true := by
  decide +kernel

theorem b_158_1600 : bothSeg evalE (oGrid.idx 158) (oGrid.dm 158) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 158) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5463609885207755392339097616326259621299106660743185633406690426430633092186⟩ ⟨false,
  10428880946075230779953318830304183945102006812964975518260765159187395740⟩ ⟨false,
  5285577872057050926327908900948814533696882376222942165783738512738199476040⟩ ⟨false,
  188759397647710056128270928633358575769635664685871966669586977396612626570⟩ = true := by
  decide +kernel

theorem b_158_2000 : bothSeg evalE (oGrid.idx 158) (oGrid.dm 158) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 158) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5285577872057050926327908900948814533696882376222942165783738512738199476040⟩ ⟨false,
  188759397647710056128270928633358575769635664685871966669586977396612626570⟩ ⟨false,
  5242887492491043930656391684281461171922332679096063649045883644439861198292⟩ ⟨false,
  232243076326889258388838737421411968792937055740457813581910660138519917458⟩ = true := by
  decide +kernel

theorem b_158_2400 : bothLoop evalE (oGrid.idx 158) (oGrid.dm 158) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 158) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5242887492491043930656391684281461171922332679096063649045883644439861198292⟩ ⟨false,
  232243076326889258388838737421411968792937055740457813581910660138519917458⟩ = true := by
  decide +kernel

theorem o_row_158 : oGrid.row evalE 158 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_158_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_158_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_158_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_158_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_158_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_158_2000).1
    (bothLoop_sound b_158_2400).1))))))

theorem n_row_158 : nGrid.row evalE 158 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_158_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_158_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_158_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_158_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_158_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_158_2000).2 (bothLoop_sound b_158_2400).2))))))

theorem b_159_0 : bothSeg evalE (oGrid.idx 159) (oGrid.dm 159) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 159) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2903181808672710905305440638954106570794463395175006670120413333325396802896⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_159_400 : bothSeg evalE (oGrid.idx 159) (oGrid.dm 159) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 159) oGrid.kl oGrid.kr 400 400 ⟨false,
  2903181808672710905305440638954106570794463395175006670120413333325396802896⟩ ⟨false, 0⟩ ⟨false,
  4693093161402669085997499215745632414216263356819370304077484375439420576542⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_159_800 : bothSeg evalE (oGrid.idx 159) (oGrid.dm 159) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 159) oGrid.kl oGrid.kr 400 800 ⟨false,
  4693093161402669085997499215745632414216263356819370304077484375439420576542⟩ ⟨false, 0⟩ ⟨false,
  5354386090198494507932451772004665162109394775570688745489490847886449499440⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_159_1200 : bothSeg evalE (oGrid.idx 159) (oGrid.dm 159) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 159) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5354386090198494507932451772004665162109394775570688745489490847886449499440⟩ ⟨false, 0⟩ ⟨false,
  5441874440928873683239730789940816421025080701987509378838450091032743599102⟩ ⟨false,
  10757704235700994470198019804533079456508550844918990089983901511869359308⟩ = true := by
  decide +kernel

theorem b_159_1600 : bothSeg evalE (oGrid.idx 159) (oGrid.dm 159) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 159) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5441874440928873683239730789940816421025080701987509378838450091032743599102⟩ ⟨false,
  10757704235700994470198019804533079456508550844918990089983901511869359308⟩ ⟨false,
  5264085038079995454182391536382775318624360391852132676293160351508706004144⟩ ⟨false,
  188846347534965998670781084105138644306696440507452752157520846297995066080⟩ = true := by
  decide +kernel

theorem b_159_2000 : bothSeg evalE (oGrid.idx 159) (oGrid.dm 159) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 159) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5264085038079995454182391536382775318624360391852132676293160351508706004144⟩ ⟨false,
  188846347534965998670781084105138644306696440507452752157520846297995066080⟩ ⟨false,
  5221649316667223501097833316763421245555771434387496464957583072713370717110⟩ ⟨false,
  232077186563716032294018858252478654405572417636839181195851142870399888254⟩ = true := by
  decide +kernel

theorem b_159_2400 : bothLoop evalE (oGrid.idx 159) (oGrid.dm 159) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 159) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5221649316667223501097833316763421245555771434387496464957583072713370717110⟩ ⟨false,
  232077186563716032294018858252478654405572417636839181195851142870399888254⟩ = true := by
  decide +kernel

theorem o_row_159 : oGrid.row evalE 159 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_159_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_159_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_159_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_159_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_159_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_159_2000).1
    (bothLoop_sound b_159_2400).1))))))

theorem n_row_159 : nGrid.row evalE 159 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_159_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_159_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_159_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_159_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_159_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_159_2000).2 (bothLoop_sound b_159_2400).2))))))

theorem b_160_0 : bothSeg evalE (oGrid.idx 160) (oGrid.dm 160) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 160) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2892070658578243034621222018525076654469088883274572967399156344501901829320⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_160_400 : bothSeg evalE (oGrid.idx 160) (oGrid.dm 160) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 160) oGrid.kl oGrid.kr 400 400 ⟨false,
  2892070658578243034621222018525076654469088883274572967399156344501901829320⟩ ⟨false, 0⟩ ⟨false,
  4675183947380551512262566524516770575241837075125204294581331664772952454910⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_160_800 : bothSeg evalE (oGrid.idx 160) (oGrid.dm 160) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 160) oGrid.kl oGrid.kr 400 800 ⟨false,
  4675183947380551512262566524516770575241837075125204294581331664772952454910⟩ ⟨false, 0⟩ ⟨false,
  5333734031784345813810148393522300608982331185765078768630227062440351541294⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_160_1200 : bothSeg evalE (oGrid.idx 160) (oGrid.dm 160) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 160) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5333734031784345813810148393522300608982331185765078768630227062440351541294⟩ ⟨false, 0⟩ ⟨false,
  5420196050604313740944801417217596934485930638585296958215908836656713028334⟩ ⟨false,
  11090283946728172854854068081532709309079653529926789824972902764248608824⟩ = true := by
  decide +kernel

theorem b_160_1600 : bothSeg evalE (oGrid.idx 160) (oGrid.dm 160) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 160) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5420196050604313740944801417217596934485930638585296958215908836656713028334⟩ ⟨false,
  11090283946728172854854068081532709309079653529926789824972902764248608824⟩ ⟨false,
  5242654189514938462794197675025272787122337048589456944200098948621254249726⟩ ⟨false,
  188931975887769899213761709448518416745603109612797441271532055910704478598⟩ = true := by
  decide +kernel

theorem b_160_2000 : bothSeg evalE (oGrid.idx 160) (oGrid.dm 160) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 160) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5242654189514938462794197675025272787122337048589456944200098948621254249726⟩ ⟨false,
  188931975887769899213761709448518416745603109612797441271532055910704478598⟩ ⟨false,
  5200471988187063051917767369672350931604535099148110833332932840071886151610⟩ ⟨false,
  231910923192780169852492775299607512796628693241092964804990812743634280730⟩ = true := by
  decide +kernel

theorem b_160_2400 : bothLoop evalE (oGrid.idx 160) (oGrid.dm 160) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 160) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5200471988187063051917767369672350931604535099148110833332932840071886151610⟩ ⟨false,
  231910923192780169852492775299607512796628693241092964804990812743634280730⟩ = true := by
  decide +kernel

theorem o_row_160 : oGrid.row evalE 160 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_160_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_160_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_160_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_160_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_160_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_160_2000).1
    (bothLoop_sound b_160_2400).1))))))

theorem n_row_160 : nGrid.row evalE 160 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_160_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_160_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_160_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_160_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_160_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_160_2000).2 (bothLoop_sound b_160_2400).2))))))

theorem b_161_0 : bothSeg evalE (oGrid.idx 161) (oGrid.dm 161) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 161) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2880993118376984379239575702838779259438786418399110813280629999307703266976⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_161_400 : bothSeg evalE (oGrid.idx 161) (oGrid.dm 161) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 161) oGrid.kl oGrid.kr 400 400 ⟨false,
  2880993118376984379239575702838779259438786418399110813280629999307703266976⟩ ⟨false, 0⟩ ⟨false,
  4657326465694590076922414415815375111714119833753837785103377933832840680432⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_161_800 : bothSeg evalE (oGrid.idx 161) (oGrid.dm 161) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 161) oGrid.kl oGrid.kr 400 800 ⟨false,
  4657326465694590076922414415815375111714119833753837785103377933832840680432⟩ ⟨false, 0⟩ ⟨false,
  5313140063579258924867028583897981096446839534404187115271281511895913588748⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_161_1200 : bothSeg evalE (oGrid.idx 161) (oGrid.dm 161) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 161) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5313140063579258924867028583897981096446839534404187115271281511895913588748⟩ ⟨false, 0⟩ ⟨false,
  5398574764571792847234283632062819044761899158252255652706327049389424542876⟩ ⟨false,
  11426402733999821801244687190197616665828408427606159631063661506798109810⟩ = true := by
  decide +kernel

theorem b_161_1600 : bothSeg evalE (oGrid.idx 161) (oGrid.dm 161) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 161) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5398574764571792847234283632062819044761899158252255652706327049389424542876⟩ ⟨false,
  11426402733999821801244687190197616665828408427606159631063661506798109810⟩ ⟨false,
  5221284962503114133512308299993317962820642244475653417887919746447776178864⟩ ⟨false,
  189016449951938601140556598502127002627077085038924166192724924529622341922⟩ = true := by
  decide +kernel

theorem b_161_2000 : bothSeg evalE (oGrid.idx 161) (oGrid.dm 161) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 161) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5221284962503114133512308299993317962820642244475653417887919746447776178864⟩ ⟨false,
  189016449951938601140556598502127002627077085038924166192724924529622341922⟩ ⟨false,
  5179355243936140512225013186040282801275324900729844566973074126038798789084⟩ ⟨false,
  231744642109860045601879724009786553172465530605321357822662501740196596562⟩ = true := by
  decide +kernel

theorem b_161_2400 : bothLoop evalE (oGrid.idx 161) (oGrid.dm 161) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 161) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5179355243936140512225013186040282801275324900729844566973074126038798789084⟩ ⟨false,
  231744642109860045601879724009786553172465530605321357822662501740196596562⟩ = true := by
  decide +kernel

theorem o_row_161 : oGrid.row evalE 161 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_161_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_161_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_161_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_161_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_161_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_161_2000).1
    (bothLoop_sound b_161_2400).1))))))

theorem n_row_161 : nGrid.row evalE 161 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_161_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_161_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_161_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_161_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_161_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_161_2000).2 (bothLoop_sound b_161_2400).2))))))

theorem b_162_0 : bothSeg evalE (oGrid.idx 162) (oGrid.dm 162) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 162) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2869949072402851453567113792997726936542742545363951253486212470523456644646⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_162_400 : bothSeg evalE (oGrid.idx 162) (oGrid.dm 162) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 162) oGrid.kl oGrid.kr 400 400 ⟨false,
  2869949072402851453567113792997726936542742545363951253486212470523456644646⟩ ⟨false, 0⟩ ⟨false,
  4639520604736684854647592293631875744432939624227244118322111665935206165198⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_162_800 : bothSeg evalE (oGrid.idx 162) (oGrid.dm 162) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 162) oGrid.kl oGrid.kr 400 800 ⟨false,
  4639520604736684854647592293631875744432939624227244118322111665935206165198⟩ ⟨false, 0⟩ ⟨false,
  5292604103073787411280759098499423305148489348885218030124514165435225185118⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_162_1200 : bothSeg evalE (oGrid.idx 162) (oGrid.dm 162) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 162) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5292604103073787411280759098499423305148489348885218030124514165435225185118⟩ ⟨false, 0⟩ ⟨false,
  5377010615028839321635325213119315601136843398300123615401798359584863388006⟩ ⟨false,
  11765944218063164192785597634393735563044009268232226247287523602844092496⟩ = true := by
  decide +kernel

theorem b_162_1600 : bothSeg evalE (oGrid.idx 162) (oGrid.dm 162) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 162) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5377010615028839321635325213119315601136843398300123615401798359584863388006⟩ ⟨false,
  11765944218063164192785597634393735563044009268232226247287523602844092496⟩ ⟨false,
  5199977518197114505979032414706430282710041292506925294047609204647284135464⟩ ⟨false,
  189100195975326019660995028429504543908255083536789194939791495024092685738⟩ = true := by
  decide +kernel

theorem b_162_2000 : bothSeg evalE (oGrid.idx 162) (oGrid.dm 162) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 162) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5199977518197114505979032414706430282710041292506925294047609204647284135464⟩ ⟨false,
  189100195975326019660995028429504543908255083536789194939791495024092685738⟩ ⟨false,
  5158299239526738269358678122509060415162340389181915460722525574494787538836⟩ ⟨false,
  231578704796244587062708711089971741854689329579873500218202756014674932322⟩ = true := by
  decide +kernel

theorem b_162_2400 : bothLoop evalE (oGrid.idx 162) (oGrid.dm 162) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 162) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5158299239526738269358678122509060415162340389181915460722525574494787538836⟩ ⟨false,
  231578704796244587062708711089971741854689329579873500218202756014674932322⟩ = true := by
  decide +kernel

theorem o_row_162 : oGrid.row evalE 162 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_162_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_162_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_162_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_162_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_162_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_162_2000).1
    (bothLoop_sound b_162_2400).1))))))

theorem n_row_162 : nGrid.row evalE 162 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_162_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_162_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_162_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_162_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_162_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_162_2000).2 (bothLoop_sound b_162_2400).2))))))

theorem b_163_0 : bothSeg evalE (oGrid.idx 163) (oGrid.dm 163) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 163) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2858938502754507365269706113824521449091307536624136374013021752675729619034⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_163_400 : bothSeg evalE (oGrid.idx 163) (oGrid.dm 163) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 163) oGrid.kl oGrid.kr 400 400 ⟨false,
  2858938502754507365269706113824521449091307536624136374013021752675729619034⟩ ⟨false, 0⟩ ⟨false,
  4621766266380980614016803384600497071131707682380285574440897273502935862412⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_163_800 : bothSeg evalE (oGrid.idx 163) (oGrid.dm 163) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 163) oGrid.kl oGrid.kr 400 800 ⟨false,
  4621766266380980614016803384600497071131707682380285574440897273502935862412⟩ ⟨false, 0⟩ ⟨false,
  5272126014804413542528494444423538447512087697177890887038272318296996250668⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_163_1200 : bothSeg evalE (oGrid.idx 163) (oGrid.dm 163) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 163) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5272126014804413542528494444423538447512087697177890887038272318296996250668⟩ ⟨false, 0⟩ ⟨false,
  5355503598170651781799312248169234164659396449907254266469284132293922005952⟩ ⟨false,
  12108758478008246083493710189700791880188878341087345605658064812848325688⟩ = true := by
  decide +kernel

theorem b_163_1600 : bothSeg evalE (oGrid.idx 163) (oGrid.dm 163) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 163) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5355503598170651781799312248169234164659396449907254266469284132293922005952⟩ ⟨false,
  12108758478008246083493710189700791880188878341087345605658064812848325688⟩ ⟨false,
  5178731524045470167693055410869311390731195116424222731313137005927545930008⟩ ⟨false,
  189183124998383044022120374055372445651899411122700843071501461019260334142⟩ = true := by
  decide +kernel

theorem b_163_2000 : bothSeg evalE (oGrid.idx 163) (oGrid.dm 163) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 163) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5178731524045470167693055410869311390731195116424222731313137005927545930008⟩ ⟨false,
  189183124998383044022120374055372445651899411122700843071501461019260334142⟩ ⟨false,
  5137303680655382774642157123833613951366878374689205594724632964599210393918⟩ ⟨false,
  231412760510927208156695464826696048885884545006562087133084757927485917268⟩ = true := by
  decide +kernel

theorem b_163_2400 : bothLoop evalE (oGrid.idx 163) (oGrid.dm 163) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 163) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5137303680655382774642157123833613951366878374689205594724632964599210393918⟩ ⟨false,
  231412760510927208156695464826696048885884545006562087133084757927485917268⟩ = true := by
  decide +kernel

theorem o_row_163 : oGrid.row evalE 163 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_163_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_163_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_163_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_163_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_163_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_163_2000).1
    (bothLoop_sound b_163_2400).1))))))

theorem n_row_163 : nGrid.row evalE 163 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_163_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_163_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_163_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_163_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_163_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_163_2000).2 (bothLoop_sound b_163_2400).2))))))

theorem b_164_0 : bothSeg evalE (oGrid.idx 164) (oGrid.dm 164) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 164) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2847961289609121031238204927912529758276971730388799693868199035871902742620⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_164_400 : bothSeg evalE (oGrid.idx 164) (oGrid.dm 164) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 164) oGrid.kl oGrid.kr 400 400 ⟨false,
  2847961289609121031238204927912529758276971730388799693868199035871902742620⟩ ⟨false, 0⟩ ⟨false,
  4604063319349713102400229153713586370162021092563306280230862744063129970120⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_164_800 : bothSeg evalE (oGrid.idx 164) (oGrid.dm 164) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 164) oGrid.kl oGrid.kr 400 800 ⟨false,
  4604063319349713102400229153713586370162021092563306280230862744063129970120⟩ ⟨false, 0⟩ ⟨false,
  5251705674544471720496667854279492125621741953583606729904335307703279425612⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_164_1200 : bothSeg evalE (oGrid.idx 164) (oGrid.dm 164) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 164) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5251705674544471720496667854279492125621741953583606729904335307703279425612⟩ ⟨false, 0⟩ ⟨false,
  5334053793775869439901141564708468937608897467365162207034740235085274317518⟩ ⟨false,
  12454668874210832257384735542125961990812313008087573203225052671658244860⟩ = true := by
  decide +kernel

theorem b_164_1600 : bothSeg evalE (oGrid.idx 164) (oGrid.dm 164) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 164) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5334053793775869439901141564708468937608897467365162207034740235085274317518⟩ ⟨false,
  12454668874210832257384735542125961990812313008087573203225052671658244860⟩ ⟨false,
  5157547065270729310369361903387305345902988472043241405783988122665210863510⟩ ⟨false,
  189264691101872300404236655636437959787464956304240400076228152266464158568⟩ = true := by
  decide +kernel

theorem b_164_2000 : bothSeg evalE (oGrid.idx 164) (oGrid.dm 164) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 164) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5157547065270729310369361903387305345902988472043241405783988122665210863510⟩ ⟨false,
  189264691101872300404236655636437959787464956304240400076228152266464158568⟩ ⟨false,
  5116368690855480489396828330404310453172824398264230090614144417814755604942⟩ ⟨false,
  231246740547335264893077624520943902386611572685286641649767533272166989112⟩ = true := by
  decide +kernel

theorem b_164_2400 : bothLoop evalE (oGrid.idx 164) (oGrid.dm 164) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 164) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5116368690855480489396828330404310453172824398264230090614144417814755604942⟩ ⟨false,
  231246740547335264893077624520943902386611572685286641649767533272166989112⟩ = true := by
  decide +kernel

theorem o_row_164 : oGrid.row evalE 164 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_164_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_164_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_164_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_164_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_164_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_164_2000).1
    (bothLoop_sound b_164_2400).1))))))

theorem n_row_164 : nGrid.row evalE 164 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_164_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_164_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_164_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_164_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_164_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_164_2000).2 (bothLoop_sound b_164_2400).2))))))

theorem b_165_0 : bothSeg evalE (oGrid.idx 165) (oGrid.dm 165) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 165) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2837017394333199740608464876621025766218519566853237632743313238398849344742⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_165_400 : bothSeg evalE (oGrid.idx 165) (oGrid.dm 165) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 165) oGrid.kl oGrid.kr 400 400 ⟨false,
  2837017394333199740608464876621025766218519566853237632743313238398849344742⟩ ⟨false, 0⟩ ⟨false,
  4586411675107842000936950044507144564329862069462046209689551970451094886930⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_165_800 : bothSeg evalE (oGrid.idx 165) (oGrid.dm 165) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 165) oGrid.kl oGrid.kr 400 800 ⟨false,
  4586411675107842000936950044507144564329862069462046209689551970451094886930⟩ ⟨false, 0⟩ ⟨false,
  5231343007170150726220496510815425596474800516545482788048293868239252136092⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_165_1200 : bothSeg evalE (oGrid.idx 165) (oGrid.dm 165) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 165) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5231343007170150726220496510815425596474800516545482788048293868239252136092⟩ ⟨false, 0⟩ ⟨false,
  5312661319338984435504603367398468051479783019265950790075291023380704352340⟩ ⟨false,
  12803477159524695392049670230544922414916635631607678710870808701960445032⟩ = true := by
  decide +kernel

theorem b_165_1600 : bothSeg evalE (oGrid.idx 165) (oGrid.dm 165) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 165) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5312661319338984435504603367398468051479783019265950790075291023380704352340⟩ ⟨false,
  12803477159524695392049670230544922414916635631607678710870808701960445032⟩ ⟨false,
  5136423775541325298232153311581485825644613487114451316283574616602694450982⟩ ⟨false,
  189345162682379621123941556728444396726255741328488713674855101250145876644⟩ = true := by
  decide +kernel

theorem b_165_2000 : bothSeg evalE (oGrid.idx 165) (oGrid.dm 165) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 165) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5136423775541325298232153311581485825644613487114451316283574616602694450982⟩ ⟨false,
  189345162682379621123941556728444396726255741328488713674855101250145876644⟩ ⟨false,
  5095493900601239109860614501299841521481233172809841316510228885275512506610⟩ ⟨false,
  231080306218396780647872301125763521494670652442074010885769150818076054658⟩ = true := by
  decide +kernel

theorem b_165_2400 : bothLoop evalE (oGrid.idx 165) (oGrid.dm 165) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 165) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5095493900601239109860614501299841521481233172809841316510228885275512506610⟩ ⟨false,
  231080306218396780647872301125763521494670652442074010885769150818076054658⟩ = true := by
  decide +kernel

theorem o_row_165 : oGrid.row evalE 165 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_165_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_165_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_165_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_165_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_165_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_165_2000).1
    (bothLoop_sound b_165_2400).1))))))

theorem n_row_165 : nGrid.row evalE 165 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_165_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_165_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_165_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_165_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_165_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_165_2000).2 (bothLoop_sound b_165_2400).2))))))

theorem b_166_0 : bothSeg evalE (oGrid.idx 166) (oGrid.dm 166) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 166) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2826106659831949472444531286265917768915752572908806728219100496408253482992⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_166_400 : bothSeg evalE (oGrid.idx 166) (oGrid.dm 166) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 166) oGrid.kl oGrid.kr 400 400 ⟨false,
  2826106659831949472444531286265917768915752572908806728219100496408253482992⟩ ⟨false, 0⟩ ⟨false,
  4568811177277676708410887463770774396980118827790159341138104720079271074876⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_166_800 : bothSeg evalE (oGrid.idx 166) (oGrid.dm 166) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 166) oGrid.kl oGrid.kr 400 800 ⟨false,
  4568811177277676708410887463770774396980118827790159341138104720079271074876⟩ ⟨false, 0⟩ ⟨false,
  5211037841298311049405269125726485151582955471048141905784284487051833233582⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_166_1200 : bothSeg evalE (oGrid.idx 166) (oGrid.dm 166) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 166) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5211037841298311049405269125726485151582955471048141905784284487051833233582⟩ ⟨false, 0⟩ ⟨false,
  5291326117311378045975608628061321354248610982116514595939151453221870157990⟩ ⟨false,
  13155046347718000026921252043591803080658285754622577538885942086000172592⟩ = true := by
  decide +kernel

theorem b_166_1600 : bothSeg evalE (oGrid.idx 166) (oGrid.dm 166) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 166) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5291326117311378045975608628061321354248610982116514595939151453221870157990⟩ ⟨false,
  13155046347718000026921252043591803080658285754622577538885942086000172592⟩ ⟨false,
  5115361584280389570305439006061696081424456564413006879870368560421733444490⟩ ⟨false,
  189424462348926838531646480315859603795612588609939652673383285900789588042⟩ = true := by
  decide +kernel

theorem b_166_2000 : bothSeg evalE (oGrid.idx 166) (oGrid.dm 166) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 166) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5115361584280389570305439006061696081424456564413006879870368560421733444490⟩ ⟨false,
  189424462348926838531646480315859603795612588609939652673383285900789588042⟩ ⟨false,
  5074679303416010896202576679419131636622053300959989394967395806876662831992⟩ ⟨false,
  230913814044499869477677239726184928059319271910853994334554013191983211870⟩ = true := by
  decide +kernel

theorem b_166_2400 : bothLoop evalE (oGrid.idx 166) (oGrid.dm 166) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 166) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5074679303416010896202576679419131636622053300959989394967395806876662831992⟩ ⟨false,
  230913814044499869477677239726184928059319271910853994334554013191983211870⟩ = true := by
  decide +kernel

theorem o_row_166 : oGrid.row evalE 166 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_166_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_166_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_166_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_166_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_166_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_166_2000).1
    (bothLoop_sound b_166_2400).1))))))

theorem n_row_166 : nGrid.row evalE 166 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_166_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_166_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_166_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_166_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_166_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_166_2000).2 (bothLoop_sound b_166_2400).2))))))

theorem b_167_0 : bothSeg evalE (oGrid.idx 167) (oGrid.dm 167) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 167) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2815229030651657587867253972974327295952489692684507472464476549479879006300⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_167_400 : bothSeg evalE (oGrid.idx 167) (oGrid.dm 167) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 167) oGrid.kl oGrid.kr 400 400 ⟨false,
  2815229030651657587867253972974327295952489692684507472464476549479879006300⟩ ⟨false, 0⟩ ⟨false,
  4551261755434376883738373247378981947137417861168795188884854026519215217114⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_167_800 : bothSeg evalE (oGrid.idx 167) (oGrid.dm 167) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 167) oGrid.kl oGrid.kr 400 800 ⟨false,
  4551261755434376883738373247378981947137417861168795188884854026519215217114⟩ ⟨false, 0⟩ ⟨false,
  5190790099805378130375174978762620709057888998977187570150261207702286481562⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_167_1200 : bothSeg evalE (oGrid.idx 167) (oGrid.dm 167) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 167) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5190790099805378130375174978762620709057888998977187570150261207702286481562⟩ ⟨false, 0⟩ ⟨false,
  5270048265590871980681204586368042727848695739237810982549111724117341830906⟩ ⟨false,
  13509410625960947055026362893940437172971392868610110140067961745413294286⟩ = true := by
  decide +kernel

theorem b_167_1600 : bothSeg evalE (oGrid.idx 167) (oGrid.dm 167) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 167) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5270048265590871980681204586368042727848695739237810982549111724117341830906⟩ ⟨false,
  13509410625960947055026362893940437172971392868610110140067961745413294286⟩ ⟨false,
  5094360645446098693630105826310366873271318363586364129460001931678952641104⟩ ⟨false,
  189502528158741048184160273657935322345403811412173292906843675340664503690⟩ = true := by
  decide +kernel

theorem b_167_2000 : bothSeg evalE (oGrid.idx 167) (oGrid.dm 167) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 167) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5094360645446098693630105826310366873271318363586364129460001931678952641104⟩ ⟨false,
  189502528158741048184160273657935322345403811412173292906843675340664503690⟩ ⟨false,
  5053925073906029689878069431411331195130071958000571796867364597911038587576⟩ ⟨false,
  230746894681460784090999801190250302883470657787279369546448373470590268748⟩ = true := by
  decide +kernel

theorem b_167_2400 : bothLoop evalE (oGrid.idx 167) (oGrid.dm 167) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 167) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5053925073906029689878069431411331195130071958000571796867364597911038587576⟩ ⟨false,
  230746894681460784090999801190250302883470657787279369546448373470590268748⟩ = true := by
  decide +kernel

theorem o_row_167 : oGrid.row evalE 167 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_167_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_167_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_167_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_167_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_167_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_167_2000).1
    (bothLoop_sound b_167_2400).1))))))

theorem n_row_167 : nGrid.row evalE 167 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_167_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_167_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_167_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_167_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_167_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_167_2000).2 (bothLoop_sound b_167_2400).2))))))

end SandierSerfaty.CertData.Box
