/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 264–275

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_264_0 : bothSeg evalE (oGrid.idx 264) (oGrid.dm 264) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 264) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1904554674390319797977926505346351498723062794202927104152314730614532268310⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_264_400 : bothSeg evalE (oGrid.idx 264) (oGrid.dm 264) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 264) oGrid.kl oGrid.kr 400 400 ⟨false,
  1904554674390319797977926505346351498723062794202927104152314730614532268310⟩ ⟨false, 0⟩ ⟨false,
  3073858020718047875042085570332616488267957674591368912365829233406219744350⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_264_800 : bothSeg evalE (oGrid.idx 264) (oGrid.dm 264) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 264) oGrid.kl oGrid.kr 400 800 ⟨false,
  3073858020718047875042085570332616488267957674591368912365829233406219744350⟩ ⟨false, 0⟩ ⟨false,
  3481321930795788126471539368070480816443469344147065703494957439189830745088⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_264_1200 : bothSeg evalE (oGrid.idx 264) (oGrid.dm 264) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 264) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3481321930795788126471539368070480816443469344147065703494957439189830745088⟩ ⟨false, 0⟩ ⟨false,
  3486183387159001663948975920985446863468758025318427309145104202495277044328⟩ ⟨false,
  34495249379166229238298642677415177344487288938304369927652677026652822634⟩ = true := by
  decide +kernel

theorem b_264_1600 : bothSeg evalE (oGrid.idx 264) (oGrid.dm 264) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 264) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3486183387159001663948975920985446863468758025318427309145104202495277044328⟩ ⟨false,
  34495249379166229238298642677415177344487288938304369927652677026652822634⟩ ⟨false,
  3328490861217649892786027185581081459958830485811311072476254838295288098618⟩ ⟨false,
  192586692419138868135322556117916787196439515148565520745327726627449411950⟩ = true := by
  decide +kernel

theorem b_264_2000 : bothSeg evalE (oGrid.idx 264) (oGrid.dm 264) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 264) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3328490861217649892786027185581081459958830485811311072476254838295288098618⟩ ⟨false,
  192586692419138868135322556117916787196439515148565520745327726627449411950⟩ ⟨false,
  3311300532505284003117608983758349352505054426403270865842437503109791678786⟩ ⟨false,
  212625947279565612715460143471570115695790892520869342726524343831772214800⟩ = true := by
  decide +kernel

theorem b_264_2400 : bothLoop evalE (oGrid.idx 264) (oGrid.dm 264) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 264) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3311300532505284003117608983758349352505054426403270865842437503109791678786⟩ ⟨false,
  212625947279565612715460143471570115695790892520869342726524343831772214800⟩ = true := by
  decide +kernel

theorem o_row_264 : oGrid.row evalE 264 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_264_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_264_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_264_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_264_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_264_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_264_2000).1
    (bothLoop_sound b_264_2400).1))))))

theorem n_row_264 : nGrid.row evalE 264 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_264_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_264_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_264_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_264_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_264_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_264_2000).2 (bothLoop_sound b_264_2400).2))))))

theorem b_265_0 : bothSeg evalE (oGrid.idx 265) (oGrid.dm 265) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 265) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1896531846004008232125306867006804783716240150216022948507684735096542290170⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_265_400 : bothSeg evalE (oGrid.idx 265) (oGrid.dm 265) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 265) oGrid.kl oGrid.kr 400 400 ⟨false,
  1896531846004008232125306867006804783716240150216022948507684735096542290170⟩ ⟨false, 0⟩ ⟨false,
  3060773096006838539325241077911831200036637841105780010217161692394794451372⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_265_800 : bothSeg evalE (oGrid.idx 265) (oGrid.dm 265) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 265) oGrid.kl oGrid.kr 400 800 ⟨false,
  3060773096006838539325241077911831200036637841105780010217161692394794451372⟩ ⟨false, 0⟩ ⟨false,
  3466143590335735872678451986641148916908459333115186421009148085648863349268⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_265_1200 : bothSeg evalE (oGrid.idx 265) (oGrid.dm 265) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 265) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3466143590335735872678451986641148916908459333115186421009148085648863349268⟩ ⟨false, 0⟩ ⟨false,
  3470624811613667367539721656227134538591448495681383774100294583940646233560⟩ ⟨false,
  34448747673349857118027459118845948654603199119698412141341504645556630030⟩ = true := by
  decide +kernel

theorem b_265_1600 : bothSeg evalE (oGrid.idx 265) (oGrid.dm 265) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 265) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3470624811613667367539721656227134538591448495681383774100294583940646233560⟩ ⟨false,
  34448747673349857118027459118845948654603199119698412141341504645556630030⟩ ⟨false,
  3312896163398156336452032522932545539695433414784152110365268224975928842128⟩ ⟨false,
  192577469750933223080250651433857376191991998531492169216633197080023557542⟩ = true := by
  decide +kernel

theorem b_265_2000 : bothSeg evalE (oGrid.idx 265) (oGrid.dm 265) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 265) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3312896163398156336452032522932545539695433414784152110365268224975928842128⟩ ⟨false,
  192577469750933223080250651433857376191991998531492169216633197080023557542⟩ ⟨false,
  3295949522557150482500857429817571304795408254963330377678451512386076370320⟩ ⟨false,
  212440230097724872366547339987667065131227111691029190195396151434476724672⟩ = true := by
  decide +kernel

theorem b_265_2400 : bothLoop evalE (oGrid.idx 265) (oGrid.dm 265) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 265) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3295949522557150482500857429817571304795408254963330377678451512386076370320⟩ ⟨false,
  212440230097724872366547339987667065131227111691029190195396151434476724672⟩ = true := by
  decide +kernel

theorem o_row_265 : oGrid.row evalE 265 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_265_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_265_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_265_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_265_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_265_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_265_2000).1
    (bothLoop_sound b_265_2400).1))))))

theorem n_row_265 : nGrid.row evalE 265 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_265_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_265_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_265_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_265_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_265_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_265_2000).2 (bothLoop_sound b_265_2400).2))))))

theorem b_266_0 : bothSeg evalE (oGrid.idx 266) (oGrid.dm 266) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 266) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1888534525991718559207340942235542335960117997952840414557410380280575699742⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_266_400 : bothSeg evalE (oGrid.idx 266) (oGrid.dm 266) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 266) oGrid.kl oGrid.kr 400 400 ⟨false,
  1888534525991718559207340942235542335960117997952840414557410380280575699742⟩ ⟨false, 0⟩ ⟨false,
  3047728619245193622717021510428863422503040307127126247002657969257014771350⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_266_800 : bothSeg evalE (oGrid.idx 266) (oGrid.dm 266) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 266) oGrid.kl oGrid.kr 400 800 ⟨false,
  3047728619245193622717021510428863422503040307127126247002657969257014771350⟩ ⟨false, 0⟩ ⟨false,
  3451011663336892505456384967075106092241637632928667117244286941435554156964⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_266_1200 : bothSeg evalE (oGrid.idx 266) (oGrid.dm 266) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 266) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3451011663336892505456384967075106092241637632928667117244286941435554156964⟩ ⟨false, 0⟩ ⟨false,
  3455118758043436099654198602514790092143605657857563052966638085439739178294⟩ ⟨false,
  34398603360812123948424222735819352852935372624353792454335344681941230260⟩ = true := by
  decide +kernel

theorem b_266_1600 : bothSeg evalE (oGrid.idx 266) (oGrid.dm 266) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 266) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3455118758043436099654198602514790092143605657857563052966638085439739178294⟩ ⟨false,
  34398603360812123948424222735819352852935372624353792454335344681941230260⟩ ⟨false,
  3297351112237140665667746075383145059584777858486926797209612342338274509430⟩ ⟨false,
  192567474537889926217808109447345813684992176713101322198833122779089639408⟩ = true := by
  decide +kernel

theorem b_266_2000 : bothSeg evalE (oGrid.idx 266) (oGrid.dm 266) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 266) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3297351112237140665667746075383145059584777858486926797209612342338274509430⟩ ⟨false,
  192567474537889926217808109447345813684992176713101322198833122779089639408⟩ ⟨false,
  3280647781925278510667674617074938417296844398814261682970429452738335718136⟩ ⟨false,
  212254719687879453757202145281448988772701811055477106249987515257356823036⟩ = true := by
  decide +kernel

theorem b_266_2400 : bothLoop evalE (oGrid.idx 266) (oGrid.dm 266) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 266) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3280647781925278510667674617074938417296844398814261682970429452738335718136⟩ ⟨false,
  212254719687879453757202145281448988772701811055477106249987515257356823036⟩ = true := by
  decide +kernel

theorem o_row_266 : oGrid.row evalE 266 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_266_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_266_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_266_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_266_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_266_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_266_2000).1
    (bothLoop_sound b_266_2400).1))))))

theorem n_row_266 : nGrid.row evalE 266 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_266_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_266_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_266_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_266_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_266_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_266_2000).2 (bothLoop_sound b_266_2400).2))))))

theorem b_267_0 : bothSeg evalE (oGrid.idx 267) (oGrid.dm 267) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 267) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1880562654562448364300660130588169246383670736216739077838320260390781627024⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_267_400 : bothSeg evalE (oGrid.idx 267) (oGrid.dm 267) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 267) oGrid.kl oGrid.kr 400 400 ⟨false,
  1880562654562448364300660130588169246383670736216739077838320260390781627024⟩ ⟨false, 0⟩ ⟨false,
  3034724547739799429462606828913820697543481039591862231154265642285621351030⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_267_800 : bothSeg evalE (oGrid.idx 267) (oGrid.dm 267) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 267) oGrid.kl oGrid.kr 400 800 ⟨false,
  3034724547739799429462606828913820697543481039591862231154265642285621351030⟩ ⟨false, 0⟩ ⟨false,
  3435926074316847149623612108776858435772515229726238252382350124638832637582⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_267_1200 : bothSeg evalE (oGrid.idx 267) (oGrid.dm 267) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 267) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3435926074316847149623612108776858435772515229726238252382350124638832637582⟩ ⟨false, 0⟩ ⟨false,
  3439664995989225577254976586233150709688085114607249001944781318814298772256⟩ ⟨false,
  34344978337114078630323049666624954223677496740534593317875657663003161708⟩ = true := by
  decide +kernel

theorem b_267_1600 : bothSeg evalE (oGrid.idx 267) (oGrid.dm 267) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 267) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3439664995989225577254976586233150709688085114607249001944781318814298772256⟩ ⟨false,
  34344978337114078630323049666624954223677496740534593317875657663003161708⟩ ⟨false,
  3281855592779428158451074336470723805727144716518693847865756074726968826480⟩ ⟨false,
  192556804314722322348991613177888162484013999141923836768737872118005459916⟩ = true := by
  decide +kernel

theorem b_267_2000 : bothSeg evalE (oGrid.idx 267) (oGrid.dm 267) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 267) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3281855592779428158451074336470723805727144716518693847865756074726968826480⟩ ⟨false,
  192556804314722322348991613177888162484013999141923836768737872118005459916⟩ ⟨false,
  3265395179337757935083667325109208542455516667473777251361495717029160038608⟩ ⟨false,
  212069561522788408850313335777028329821799724974511557600101598492081231924⟩ = true := by
  decide +kernel

theorem b_267_2400 : bothLoop evalE (oGrid.idx 267) (oGrid.dm 267) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 267) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3265395179337757935083667325109208542455516667473777251361495717029160038608⟩ ⟨false,
  212069561522788408850313335777028329821799724974511557600101598492081231924⟩ = true := by
  decide +kernel

theorem o_row_267 : oGrid.row evalE 267 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_267_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_267_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_267_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_267_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_267_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_267_2000).1
    (bothLoop_sound b_267_2400).1))))))

theorem n_row_267 : nGrid.row evalE 267 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_267_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_267_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_267_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_267_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_267_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_267_2000).2 (bothLoop_sound b_267_2400).2))))))

theorem b_268_0 : bothSeg evalE (oGrid.idx 268) (oGrid.dm 268) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 268) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1872616181711765045441167110881976601782575439577661317653521634162299761652⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_268_400 : bothSeg evalE (oGrid.idx 268) (oGrid.dm 268) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 268) oGrid.kl oGrid.kr 400 400 ⟨false,
  1872616181711765045441167110881976601782575439577661317653521634162299761652⟩ ⟨false, 0⟩ ⟨false,
  3021760753641483278119517155268478545800369035157189512063709803948049440490⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_268_800 : bothSeg evalE (oGrid.idx 268) (oGrid.dm 268) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 268) oGrid.kl oGrid.kr 400 800 ⟨false,
  3021760753641483278119517155268478545800369035157189512063709803948049440490⟩ ⟨false, 0⟩ ⟨false,
  3420886664665665885406521208912983584548028000795221275924068471575262727546⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_268_1200 : bothSeg evalE (oGrid.idx 268) (oGrid.dm 268) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 268) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3420886664665665885406521208912983584548028000795221275924068471575262727546⟩ ⟨false, 0⟩ ⟨false,
  3424263334214910023726807101318665425927957474453890152236748788400621605388⟩ ⟨false,
  34287879757275129100304913312522918618793585973062548628280533144928927886⟩ = true := by
  decide +kernel

theorem b_268_1600 : bothSeg evalE (oGrid.idx 268) (oGrid.dm 268) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 268) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3424263334214910023726807101318665425927957474453890152236748788400621605388⟩ ⟨false,
  34287879757275129100304913312522918618793585973062548628280533144928927886⟩ ⟨false,
  3266409531676667761418624690762911851209866305972532734467471827567671568500⟩ ⟨false,
  192545244184049939849434376622171562660754655663060886183708285972173093920⟩ = true := by
  decide +kernel

theorem b_268_2000 : bothSeg evalE (oGrid.idx 268) (oGrid.dm 268) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 268) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3266409531676667761418624690762911851209866305972532734467471827567671568500⟩ ⟨false,
  192545244184049939849434376622171562660754655663060886183708285972173093920⟩ ⟨false,
  3250191610339656508902276438394941154491564480618546121809705011798128847622⟩ ⟨false,
  211884733162931234305778952408810724947028176801486091364641941604298859052⟩ = true := by
  decide +kernel

theorem b_268_2400 : bothLoop evalE (oGrid.idx 268) (oGrid.dm 268) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 268) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3250191610339656508902276438394941154491564480618546121809705011798128847622⟩ ⟨false,
  211884733162931234305778952408810724947028176801486091364641941604298859052⟩ = true := by
  decide +kernel

theorem o_row_268 : oGrid.row evalE 268 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_268_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_268_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_268_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_268_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_268_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_268_2000).1
    (bothLoop_sound b_268_2400).1))))))

theorem n_row_268 : nGrid.row evalE 268 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_268_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_268_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_268_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_268_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_268_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_268_2000).2 (bothLoop_sound b_268_2400).2))))))

theorem b_269_0 : bothSeg evalE (oGrid.idx 269) (oGrid.dm 269) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 269) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1864695027336802625335586836295940196974193130113905361283482860084327990498⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_269_400 : bothSeg evalE (oGrid.idx 269) (oGrid.dm 269) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 269) oGrid.kl oGrid.kr 400 400 ⟨false,
  1864695027336802625335586836295940196974193130113905361283482860084327990498⟩ ⟨false, 0⟩ ⟨false,
  3008837144334857275855439778483657453862038777565811284699368356209953219666⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_269_800 : bothSeg evalE (oGrid.idx 269) (oGrid.dm 269) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 269) oGrid.kl oGrid.kr 400 800 ⟨false,
  3008837144334857275855439778483657453862038777565811284699368356209953219666⟩ ⟨false, 0⟩ ⟨false,
  3405893365655402647326084851213694922512080168356834930967809640840586224784⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_269_1200 : bothSeg evalE (oGrid.idx 269) (oGrid.dm 269) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 269) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3405893365655402647326084851213694922512080168356834930967809640840586224784⟩ ⟨false, 0⟩ ⟨false,
  3408913383630844903447751611839237110706853028660229335537687962483294398216⟩ ⟨false,
  34227630935716134356225303734363828874768258665552225266883282946624572296⟩ = true := by
  decide +kernel

theorem b_269_1600 : bothSeg evalE (oGrid.idx 269) (oGrid.dm 269) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 269) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3408913383630844903447751611839237110706853028660229335537687962483294398216⟩ ⟨false,
  34227630935716134356225303734363828874768258665552225266883282946624572296⟩ ⟨false,
  3251012831121175070880129550367615330661880110517161442643361843519958668124⟩ ⟨false,
  192532905889390428264785659763293717123097687104592108200903143218209294558⟩ = true := by
  decide +kernel

theorem b_269_2000 : bothSeg evalE (oGrid.idx 269) (oGrid.dm 269) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 269) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3251012831121175070880129550367615330661880110517161442643361843519958668124⟩ ⟨false,
  192532905889390428264785659763293717123097687104592108200903143218209294558⟩ ⟨false,
  3235036941431704538064240542335004351189390404921443153738899484393601909516⟩ ⟨false,
  211699863743543707648288714728938668841334751192491826260262672204624173516⟩ = true := by
  decide +kernel

theorem b_269_2400 : bothLoop evalE (oGrid.idx 269) (oGrid.dm 269) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 269) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3235036941431704538064240542335004351189390404921443153738899484393601909516⟩ ⟨false,
  211699863743543707648288714728938668841334751192491826260262672204624173516⟩ = true := by
  decide +kernel

theorem o_row_269 : oGrid.row evalE 269 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_269_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_269_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_269_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_269_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_269_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_269_2000).1
    (bothLoop_sound b_269_2400).1))))))

theorem n_row_269 : nGrid.row evalE 269 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_269_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_269_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_269_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_269_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_269_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_269_2000).2 (bothLoop_sound b_269_2400).2))))))

theorem b_270_0 : bothSeg evalE (oGrid.idx 270) (oGrid.dm 270) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 270) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1856799109561341424630385567478582571102089341532326609693918241436912775444⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_270_400 : bothSeg evalE (oGrid.idx 270) (oGrid.dm 270) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 270) oGrid.kl oGrid.kr 400 400 ⟨false,
  1856799109561341424630385567478582571102089341532326609693918241436912775444⟩ ⟨false, 0⟩ ⟨false,
  2995953608853119627101422697596627001811174562906036483749845193109975203806⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_270_800 : bothSeg evalE (oGrid.idx 270) (oGrid.dm 270) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 270) oGrid.kl oGrid.kr 400 800 ⟨false,
  2995953608853119627101422697596627001811174562906036483749845193109975203806⟩ ⟨false, 0⟩ ⟨false,
  3390946084745020140955229204322204485432240267748699430729259523594029931456⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_270_1200 : bothSeg evalE (oGrid.idx 270) (oGrid.dm 270) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 270) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3390946084745020140955229204322204485432240267748699430729259523594029931456⟩ ⟨false, 0⟩ ⟨false,
  3393614896048621481386865529352320837476578891173170973806562732927170189962⟩ ⟨false,
  34166343638127158497020219403907411036185547966691736902972069132722111070⟩ = true := by
  decide +kernel

theorem b_270_1600 : bothSeg evalE (oGrid.idx 270) (oGrid.dm 270) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 270) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3393614896048621481386865529352320837476578891173170973806562732927170189962⟩ ⟨false,
  34166343638127158497020219403907411036185547966691736902972069132722111070⟩ ⟨false,
  3235665348115319984393259992609092308959674424194054450739748006044276217918⟩ ⟨false,
  192519809637289555855147179652340658282863989852439618499918018495589468408⟩ = true := by
  decide +kernel

theorem b_270_2000 : bothSeg evalE (oGrid.idx 270) (oGrid.dm 270) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 270) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3235665348115319984393259992609092308959674424194054450739748006044276217918⟩ ⟨false,
  192519809637289555855147179652340658282863989852439618499918018495589468408⟩ ⟨false,
  3219930983835803873475488176548159692544391304747428816641335615081723692728⟩ ⟨false,
  211514906117606635859799378388729758537187923873831590418020538312572499246⟩ = true := by
  decide +kernel

theorem b_270_2400 : bothLoop evalE (oGrid.idx 270) (oGrid.dm 270) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 270) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3219930983835803873475488176548159692544391304747428816641335615081723692728⟩ ⟨false,
  211514906117606635859799378388729758537187923873831590418020538312572499246⟩ = true := by
  decide +kernel

theorem o_row_270 : oGrid.row evalE 270 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_270_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_270_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_270_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_270_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_270_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_270_2000).1
    (bothLoop_sound b_270_2400).1))))))

theorem n_row_270 : nGrid.row evalE 270 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_270_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_270_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_270_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_270_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_270_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_270_2000).2 (bothLoop_sound b_270_2400).2))))))

theorem b_271_0 : bothSeg evalE (oGrid.idx 271) (oGrid.dm 271) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 271) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1848928372709508399589410537743926505740336458958453914909839344872558648524⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_271_400 : bothSeg evalE (oGrid.idx 271) (oGrid.dm 271) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 271) oGrid.kl oGrid.kr 400 400 ⟨false,
  1848928372709508399589410537743926505740336458958453914909839344872558648524⟩ ⟨false, 0⟩ ⟨false,
  2983110059205264209904475828457490473043225692479511089716184002266615538996⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_271_800 : bothSeg evalE (oGrid.idx 271) (oGrid.dm 271) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 271) oGrid.kl oGrid.kr 400 800 ⟨false,
  2983110059205264209904475828457490473043225692479511089716184002266615538996⟩ ⟨false, 0⟩ ⟨false,
  3376044658887684022160024928413197304445618359285513194961593584827070626998⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_271_1200 : bothSeg evalE (oGrid.idx 271) (oGrid.dm 271) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 271) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3376044658887684022160024928413197304445618359285513194961593584827070626998⟩ ⟨false, 0⟩ ⟨false,
  3378367418302486248048281997689113421963657399451786281592083002638338167562⟩ ⟨false,
  34105152970396378808320265984425296987769231243097427170707597899304873892⟩ = true := by
  decide +kernel

theorem b_271_1600 : bothSeg evalE (oGrid.idx 271) (oGrid.dm 271) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 271) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3378367418302486248048281997689113421963657399451786281592083002638338167562⟩ ⟨false,
  34105152970396378808320265984425296987769231243097427170707597899304873892⟩ ⟨false,
  3220366823602698658433094286887308422228691127111164891842174030847962023946⟩ ⟨false,
  192506096817110027956829226075837838659813330991945003907389966003513946310⟩ = true := by
  decide +kernel

theorem b_271_2000 : bothSeg evalE (oGrid.idx 271) (oGrid.dm 271) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 271) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3220366823602698658433094286887308422228691127111164891842174030847962023946⟩ ⟨false,
  192506096817110027956829226075837838659813330991945003907389966003513946310⟩ ⟨false,
  3204873457217844191410808130029269583081383480500825481680413587474103798778⟩ ⟨false,
  211331083905144019874485709423351881270186501497028189312244213113213528988⟩ = true := by
  decide +kernel

theorem b_271_2400 : bothLoop evalE (oGrid.idx 271) (oGrid.dm 271) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 271) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3204873457217844191410808130029269583081383480500825481680413587474103798778⟩ ⟨false,
  211331083905144019874485709423351881270186501497028189312244213113213528988⟩ = true := by
  decide +kernel

theorem o_row_271 : oGrid.row evalE 271 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_271_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_271_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_271_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_271_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_271_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_271_2000).1
    (bothLoop_sound b_271_2400).1))))))

theorem n_row_271 : nGrid.row evalE 271 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_271_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_271_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_271_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_271_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_271_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_271_2000).2 (bothLoop_sound b_271_2400).2))))))

theorem b_272_0 : bothSeg evalE (oGrid.idx 272) (oGrid.dm 272) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 272) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1841082749488335691392738465272571337012949540637456612470931467029661573008⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_272_400 : bothSeg evalE (oGrid.idx 272) (oGrid.dm 272) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 272) oGrid.kl oGrid.kr 400 400 ⟨false,
  1841082749488335691392738465272571337012949540637456612470931467029661573008⟩ ⟨false, 0⟩ ⟨false,
  2970306420800311838410309202483259470818060805585018491740289360041599932744⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_272_800 : bothSeg evalE (oGrid.idx 272) (oGrid.dm 272) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 272) oGrid.kl oGrid.kr 400 800 ⟨false,
  2970306420800311838410309202483259470818060805585018491740289360041599932744⟩ ⟨false, 0⟩ ⟨false,
  3361189059183554837104671416400151603559661651344737057380856910890239051634⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_272_1200 : bothSeg evalE (oGrid.idx 272) (oGrid.dm 272) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 272) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3361189059183554837104671416400151603559661651344737057380856910890239051634⟩ ⟨false, 0⟩ ⟨false,
  3363170834981110828702125370884620560587132100524883889531575133730277459460⟩ ⟨false,
  34043940412679803971265269078047193196430127076841322863635599971543799768⟩ = true := by
  decide +kernel

theorem b_272_1600 : bothSeg evalE (oGrid.idx 272) (oGrid.dm 272) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 272) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3363170834981110828702125370884620560587132100524883889531575133730277459460⟩ ⟨false,
  34043940412679803971265269078047193196430127076841322863635599971543799768⟩ ⟨false,
  3205117367774628636788897603889893569432154779086322434357323088104505158266⟩ ⟨false,
  192491590761667248059834014869440210157850928064789940919015097954400065764⟩ = true := by
  decide +kernel

theorem b_272_2000 : bothSeg evalE (oGrid.idx 272) (oGrid.dm 272) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 272) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3205117367774628636788897603889893569432154779086322434357323088104505158266⟩ ⟨false,
  192491590761667248059834014869440210157850928064789940919015097954400065764⟩ ⟨false,
  3189864402703290543207612256165583860229668735388827759859498135654419200578⟩ ⟨false,
  211147082128883898349444942399765225459404748712368639215201598817831804498⟩ = true := by
  decide +kernel

theorem b_272_2400 : bothLoop evalE (oGrid.idx 272) (oGrid.dm 272) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 272) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3189864402703290543207612256165583860229668735388827759859498135654419200578⟩ ⟨false,
  211147082128883898349444942399765225459404748712368639215201598817831804498⟩ = true := by
  decide +kernel

theorem o_row_272 : oGrid.row evalE 272 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_272_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_272_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_272_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_272_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_272_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_272_2000).1
    (bothLoop_sound b_272_2400).1))))))

theorem n_row_272 : nGrid.row evalE 272 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_272_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_272_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_272_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_272_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_272_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_272_2000).2 (bothLoop_sound b_272_2400).2))))))

theorem b_273_0 : bothSeg evalE (oGrid.idx 273) (oGrid.dm 273) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 273) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1833262185864145719609769818616232461470135133625404693003649763070480689660⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_273_400 : bothSeg evalE (oGrid.idx 273) (oGrid.dm 273) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 273) oGrid.kl oGrid.kr 400 400 ⟨false,
  1833262185864145719609769818616232461470135133625404693003649763070480689660⟩ ⟨false, 0⟩ ⟨false,
  2957542602518931220583601693807840231284512105512154724968185441903425234824⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_273_800 : bothSeg evalE (oGrid.idx 273) (oGrid.dm 273) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 273) oGrid.kl oGrid.kr 400 800 ⟨false,
  2957542602518931220583601693807840231284512105512154724968185441903425234824⟩ ⟨false, 0⟩ ⟨false,
  3346379174194669459338175832050041251771938640160136736980994780599312468036⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_273_1200 : bothSeg evalE (oGrid.idx 273) (oGrid.dm 273) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 273) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3346379174194669459338175832050041251771938640160136736980994780599312468036⟩ ⟨false, 0⟩ ⟨false,
  3348024706248226414340958104076706812518754570670184078291181376314781466296⟩ ⟨false,
  33982792566160555782631063037639284658184562686183361794042794693357714542⟩ = true := by
  decide +kernel

theorem b_273_1600 : bothSeg evalE (oGrid.idx 273) (oGrid.dm 273) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 273) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3348024706248226414340958104076706812518754570670184078291181376314781466296⟩ ⟨false,
  33982792566160555782631063037639284658184562686183361794042794693357714542⟩ ⟨false,
  3189916681839560744156811420417583473903357032240060632227031009004006317954⟩ ⟨false,
  192476409641513882811183753021078079097159892315215369571053024783510761942⟩ = true := by
  decide +kernel

theorem b_273_2000 : bothSeg evalE (oGrid.idx 273) (oGrid.dm 273) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 273) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3189916681839560744156811420417583473903357032240060632227031009004006317954⟩ ⟨false,
  192476409641513882811183753021078079097159892315215369571053024783510761942⟩ ⟨false,
  3174903524915793975361944529492300774592063143465535055844665218564955294540⟩ ⟨false,
  210963164754746331596602389459810227566937549996400769489211885935921964192⟩ = true := by
  decide +kernel

theorem b_273_2400 : bothLoop evalE (oGrid.idx 273) (oGrid.dm 273) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 273) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3174903524915793975361944529492300774592063143465535055844665218564955294540⟩ ⟨false,
  210963164754746331596602389459810227566937549996400769489211885935921964192⟩ = true := by
  decide +kernel

theorem o_row_273 : oGrid.row evalE 273 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_273_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_273_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_273_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_273_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_273_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_273_2000).1
    (bothLoop_sound b_273_2400).1))))))

theorem n_row_273 : nGrid.row evalE 273 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_273_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_273_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_273_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_273_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_273_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_273_2000).2 (bothLoop_sound b_273_2400).2))))))

theorem b_274_0 : bothSeg evalE (oGrid.idx 274) (oGrid.dm 274) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 274) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1825466596748292964192376977661911887279818881582690566489203809996804503358⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_274_400 : bothSeg evalE (oGrid.idx 274) (oGrid.dm 274) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 274) oGrid.kl oGrid.kr 400 400 ⟨false,
  1825466596748292964192376977661911887279818881582690566489203809996804503358⟩ ⟨false, 0⟩ ⟨false,
  2944818466715698661669126903211056675305070043667006267357302355758103993734⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_274_800 : bothSeg evalE (oGrid.idx 274) (oGrid.dm 274) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 274) oGrid.kl oGrid.kr 400 800 ⟨false,
  2944818466715698661669126903211056675305070043667006267357302355758103993734⟩ ⟨false, 0⟩ ⟨false,
  3331614855094635688758451518022698067938638490953456137259042244604051615654⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_274_1200 : bothSeg evalE (oGrid.idx 274) (oGrid.dm 274) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 274) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3331614855094635688758451518022698067938638490953456137259042244604051615654⟩ ⟨false, 0⟩ ⟨false,
  3332928658693174744292898127460934490389452789637865425492741226212216508120⟩ ⟨false,
  33921811666204470470800802280564525739806533973576202425428022651414840184⟩ = true := by
  decide +kernel

theorem b_274_1600 : bothSeg evalE (oGrid.idx 274) (oGrid.dm 274) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 274) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3332928658693174744292898127460934490389452789637865425492741226212216508120⟩ ⟨false,
  33921811666204470470800802280564525739806533973576202425428022651414840184⟩ ⟨false,
  3174764729923511716694491290902131656151002338683662960210965425527916905898⟩ ⟨false,
  192460593499520775796187573486529542619861468800864871045831156163132946634⟩ = true := by
  decide +kernel

theorem b_274_2000 : bothSeg evalE (oGrid.idx 274) (oGrid.dm 274) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 274) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3174764729923511716694491290902131656151002338683662960210965425527916905898⟩ ⟨false,
  192460593499520775796187573486529542619861468800864871045831156163132946634⟩ ⟨false,
  3159990734440001270246926172261951986279738137160156428883220851463216339720⟩ ⟨false,
  210779802435866965930743655529257586644867986662474834158585445235934101178⟩ = true := by
  decide +kernel

theorem b_274_2400 : bothLoop evalE (oGrid.idx 274) (oGrid.dm 274) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 274) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3159990734440001270246926172261951986279738137160156428883220851463216339720⟩ ⟨false,
  210779802435866965930743655529257586644867986662474834158585445235934101178⟩ = true := by
  decide +kernel

theorem o_row_274 : oGrid.row evalE 274 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_274_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_274_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_274_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_274_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_274_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_274_2000).1
    (bothLoop_sound b_274_2400).1))))))

theorem n_row_274 : nGrid.row evalE 274 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_274_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_274_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_274_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_274_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_274_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_274_2000).2 (bothLoop_sound b_274_2400).2))))))

theorem b_275_0 : bothSeg evalE (oGrid.idx 275) (oGrid.dm 275) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 275) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1817695953831457045464839999947385034057983389207490717760979679237227338830⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_275_400 : bothSeg evalE (oGrid.idx 275) (oGrid.dm 275) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 275) oGrid.kl oGrid.kr 400 400 ⟨false,
  1817695953831457045464839999947385034057983389207490717760979679237227338830⟩ ⟨false, 0⟩ ⟨false,
  2932133972020490038912677337397482112853517757853800252492670417428492568744⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_275_800 : bothSeg evalE (oGrid.idx 275) (oGrid.dm 275) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 275) oGrid.kl oGrid.kr 400 800 ⟨false,
  2932133972020490038912677337397482112853517757853800252492670417428492568744⟩ ⟨false, 0⟩ ⟨false,
  3316896063148532317593986886200963819384825364453964957958508969694981011280⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_275_1200 : bothSeg evalE (oGrid.idx 275) (oGrid.dm 275) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 275) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3316896063148532317593986886200963819384825364453964957958508969694981011280⟩ ⟨false, 0⟩ ⟨false,
  3317882674977818204890908525314377751399611916722158589914028717126299099716⟩ ⟨false,
  33860926882540987348481608573136671693242842258158727859763547733381179178⟩ = true := by
  decide +kernel

theorem b_275_1600 : bothSeg evalE (oGrid.idx 275) (oGrid.dm 275) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 275) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3317882674977818204890908525314377751399611916722158589914028717126299099716⟩ ⟨false,
  33860926882540987348481608573136671693242842258158727859763547733381179178⟩ ⟨false,
  3159661553147384324760073231250662462383830981759754543434253927560840709886⟩ ⟨false,
  192444112006202566083751407867028886859955508249210714247806467322704061270⟩ = true := by
  decide +kernel

theorem b_275_2000 : bothSeg evalE (oGrid.idx 275) (oGrid.dm 275) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 275) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3159661553147384324760073231250662462383830981759754543434253927560840709886⟩ ⟨false,
  192444112006202566083751407867028886859955508249210714247806467322704061270⟩ ⟨false,
  3145126014866419643555538293599822501798037442008375629547752769904369721052⟩ ⟨false,
  210596840589669592640665292641810878941001251374360830079170425920975439050⟩ = true := by
  decide +kernel

theorem b_275_2400 : bothLoop evalE (oGrid.idx 275) (oGrid.dm 275) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 275) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3145126014866419643555538293599822501798037442008375629547752769904369721052⟩ ⟨false,
  210596840589669592640665292641810878941001251374360830079170425920975439050⟩ = true := by
  decide +kernel

theorem o_row_275 : oGrid.row evalE 275 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_275_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_275_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_275_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_275_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_275_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_275_2000).1
    (bothLoop_sound b_275_2400).1))))))

theorem n_row_275 : nGrid.row evalE 275 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_275_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_275_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_275_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_275_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_275_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_275_2000).2 (bothLoop_sound b_275_2400).2))))))

end SandierSerfaty.CertData.Box
