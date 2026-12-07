/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1608–1619

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1608_0 : bothSeg evalE (oGrid.idx 1608) (oGrid.dm 1608) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1608) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  62601236440512512502053949138475564493949631216101998511840545390316368846⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1608_400 : bothSeg evalE (oGrid.idx 1608) (oGrid.dm 1608) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1608) oGrid.kl oGrid.kr 400 400 ⟨false,
  62601236440512512502053949138475564493949631216101998511840545390316368846⟩ ⟨false, 0⟩ ⟨false,
  127925825238621081329347649264973195191895609581675493830155624725108868288⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1608_800 : bothSeg evalE (oGrid.idx 1608) (oGrid.dm 1608) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1608) oGrid.kl oGrid.kr 400 800 ⟨false,
  127925825238621081329347649264973195191895609581675493830155624725108868288⟩ ⟨false, 0⟩ ⟨false,
  226074255646502984703857605119625269549338690498089419436090911455427166420⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1608_1200 : bothSeg evalE (oGrid.idx 1608) (oGrid.dm 1608) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1608) oGrid.kl oGrid.kr 400 1200 ⟨false,
  226074255646502984703857605119625269549338690498089419436090911455427166420⟩ ⟨false, 0⟩ ⟨false,
  367555090989137932859847717019155544197730259415332185612007536939676419476⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1608_1600 : bothSeg evalE (oGrid.idx 1608) (oGrid.dm 1608) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1608) oGrid.kl oGrid.kr 400 1600 ⟨false,
  367555090989137932859847717019155544197730259415332185612007536939676419476⟩ ⟨false, 0⟩ ⟨false,
  555921852770873505865507250372701818427335003310876717571678104749890612322⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1608_2000 : bothSeg evalE (oGrid.idx 1608) (oGrid.dm 1608) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1608) oGrid.kl oGrid.kr 400 2000 ⟨false,
  555921852770873505865507250372701818427335003310876717571678104749890612322⟩ ⟨false, 0⟩ ⟨false,
  790189482578223408675987031218172650071843103405640893158922132911551419230⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1608_2400 : bothLoop evalE (oGrid.idx 1608) (oGrid.dm 1608) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1608) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  790189482578223408675987031218172650071843103405640893158922132911551419230⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1608 : oGrid.row evalE 1608 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1608_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1608_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1608_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1608_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1608_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1608_2000).1
    (bothLoop_sound b_1608_2400).1))))))

theorem n_row_1608 : nGrid.row evalE 1608 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1608_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1608_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1608_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1608_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1608_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1608_2000).2 (bothLoop_sound b_1608_2400).2))))))

theorem b_1609_0 : bothSeg evalE (oGrid.idx 1609) (oGrid.dm 1609) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1609) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  62325827445945941420171312599182188337822757387361710421583606668385196782⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1609_400 : bothSeg evalE (oGrid.idx 1609) (oGrid.dm 1609) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1609) oGrid.kl oGrid.kr 400 400 ⟨false,
  62325827445945941420171312599182188337822757387361710421583606668385196782⟩ ⟨false, 0⟩ ⟨false,
  127924593631425430566223781439295727984412898114729330390420494570005684726⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1609_800 : bothSeg evalE (oGrid.idx 1609) (oGrid.dm 1609) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1609) oGrid.kl oGrid.kr 400 800 ⟨false,
  127924593631425430566223781439295727984412898114729330390420494570005684726⟩ ⟨false, 0⟩ ⟨false,
  226415254574066638569403415545106807186218998709092456813190545902726388046⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1609_1200 : bothSeg evalE (oGrid.idx 1609) (oGrid.dm 1609) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1609) oGrid.kl oGrid.kr 400 1200 ⟨false,
  226415254574066638569403415545106807186218998709092456813190545902726388046⟩ ⟨false, 0⟩ ⟨false,
  368200384138326521970256297828181427308539042961060297744472885807621171008⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1609_1600 : bothSeg evalE (oGrid.idx 1609) (oGrid.dm 1609) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1609) oGrid.kl oGrid.kr 400 1600 ⟨false,
  368200384138326521970256297828181427308539042961060297744472885807621171008⟩ ⟨false, 0⟩ ⟨false,
  556836415643875235793999466710688914336642131565708223864272922466938237072⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1609_2000 : bothSeg evalE (oGrid.idx 1609) (oGrid.dm 1609) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1609) oGrid.kl oGrid.kr 400 2000 ⟨false,
  556836415643875235793999466710688914336642131565708223864272922466938237072⟩ ⟨false, 0⟩ ⟨false,
  791344647435774296438378127493846894651809315186275713884444751001882552728⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1609_2400 : bothLoop evalE (oGrid.idx 1609) (oGrid.dm 1609) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1609) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  791344647435774296438378127493846894651809315186275713884444751001882552728⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1609 : oGrid.row evalE 1609 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1609_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1609_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1609_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1609_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1609_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1609_2000).1
    (bothLoop_sound b_1609_2400).1))))))

theorem n_row_1609 : nGrid.row evalE 1609 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1609_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1609_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1609_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1609_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1609_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1609_2000).2 (bothLoop_sound b_1609_2400).2))))))

theorem b_1610_0 : bothSeg evalE (oGrid.idx 1610) (oGrid.dm 1610) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1610) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  62061252808914440416934935357046444777670396198774174172807258484581934626⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1610_400 : bothSeg evalE (oGrid.idx 1610) (oGrid.dm 1610) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1610) oGrid.kl oGrid.kr 400 400 ⟨false,
  62061252808914440416934935357046444777670396198774174172807258484581934626⟩ ⟨false, 0⟩ ⟨false,
  127939944264833741562055121591397764070535237664738425140566182720775590382⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1610_800 : bothSeg evalE (oGrid.idx 1610) (oGrid.dm 1610) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1610) oGrid.kl oGrid.kr 400 800 ⟨false,
  127939944264833741562055121591397764070535237664738425140566182720775590382⟩ ⟨false, 0⟩ ⟨false,
  226772771413211838414867843527253179409409962944882792631757843630730460426⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1610_1200 : bothSeg evalE (oGrid.idx 1610) (oGrid.dm 1610) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1610) oGrid.kl oGrid.kr 400 1200 ⟨false,
  226772771413211838414867843527253179409409962944882792631757843630730460426⟩ ⟨false, 0⟩ ⟨false,
  368862172129430085545936316774297681652047980237527894866626311994775242352⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1610_1600 : bothSeg evalE (oGrid.idx 1610) (oGrid.dm 1610) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1610) oGrid.kl oGrid.kr 400 1600 ⟨false,
  368862172129430085545936316774297681652047980237527894866626311994775242352⟩ ⟨false, 0⟩ ⟨false,
  557767480833057909181146315426631375008904362753355605866583291216353450900⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1610_2000 : bothSeg evalE (oGrid.idx 1610) (oGrid.dm 1610) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1610) oGrid.kl oGrid.kr 400 2000 ⟨false,
  557767480833057909181146315426631375008904362753355605866583291216353450900⟩ ⟨false, 0⟩ ⟨false,
  792516340024431692875868998235791806641297511529827628004888264107015797990⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1610_2400 : bothLoop evalE (oGrid.idx 1610) (oGrid.dm 1610) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1610) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  792516340024431692875868998235791806641297511529827628004888264107015797990⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1610 : oGrid.row evalE 1610 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1610_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1610_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1610_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1610_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1610_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1610_2000).1
    (bothLoop_sound b_1610_2400).1))))))

theorem n_row_1610 : nGrid.row evalE 1610 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1610_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1610_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1610_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1610_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1610_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1610_2000).2 (bothLoop_sound b_1610_2400).2))))))

theorem b_1611_0 : bothSeg evalE (oGrid.idx 1611) (oGrid.dm 1611) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1611) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  61807937836092662479657694286512579113163043971006928394931208299935811560⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1611_400 : bothSeg evalE (oGrid.idx 1611) (oGrid.dm 1611) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1611) oGrid.kl oGrid.kr 400 400 ⟨false,
  61807937836092662479657694286512579113163043971006928394931208299935811560⟩ ⟨false, 0⟩ ⟨false,
  127972110421648698553962439777657356764161631028697088835478084692797846922⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1611_800 : bothSeg evalE (oGrid.idx 1611) (oGrid.dm 1611) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1611) oGrid.kl oGrid.kr 400 800 ⟨false,
  127972110421648698553962439777657356764161631028697088835478084692797846922⟩ ⟨false, 0⟩ ⟨false,
  227147039476873431273842738389813993231411470957011560160943032658305839228⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1611_1200 : bothSeg evalE (oGrid.idx 1611) (oGrid.dm 1611) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1611) oGrid.kl oGrid.kr 400 1200 ⟨false,
  227147039476873431273842738389813993231411470957011560160943032658305839228⟩ ⟨false, 0⟩ ⟨false,
  369540688254126779808673922804756228084229620984381927570806316856268966760⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1611_1600 : bothSeg evalE (oGrid.idx 1611) (oGrid.dm 1611) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1611) oGrid.kl oGrid.kr 400 1600 ⟨false,
  369540688254126779808673922804756228084229620984381927570806316856268966760⟩ ⟨false, 0⟩ ⟨false,
  558715281583022845893708565482144769074341637424869021271862851467777264130⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1611_2000 : bothSeg evalE (oGrid.idx 1611) (oGrid.dm 1611) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1611) oGrid.kl oGrid.kr 400 2000 ⟨false,
  558715281583022845893708565482144769074341637424869021271862851467777264130⟩ ⟨false, 0⟩ ⟨false,
  793704793536822940783685552899845773819908498571960734888025587169233072256⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1611_2400 : bothLoop evalE (oGrid.idx 1611) (oGrid.dm 1611) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1611) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  793704793536822940783685552899845773819908498571960734888025587169233072256⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1611 : oGrid.row evalE 1611 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1611_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1611_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1611_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1611_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1611_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1611_2000).1
    (bothLoop_sound b_1611_2400).1))))))

theorem n_row_1611 : nGrid.row evalE 1611 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1611_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1611_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1611_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1611_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1611_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1611_2000).2 (bothLoop_sound b_1611_2400).2))))))

theorem b_1612_0 : bothSeg evalE (oGrid.idx 1612) (oGrid.dm 1612) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1612) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  61566286735463244702317417162786513807605001830443226126847891071317307536⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1612_400 : bothSeg evalE (oGrid.idx 1612) (oGrid.dm 1612) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1612) oGrid.kl oGrid.kr 400 400 ⟨false,
  61566286735463244702317417162786513807605001830443226126847891071317307536⟩ ⟨false, 0⟩ ⟨false,
  128021302308411983788216245321346938692543034223908408845131287495903417876⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1612_800 : bothSeg evalE (oGrid.idx 1612) (oGrid.dm 1612) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1612) oGrid.kl oGrid.kr 400 800 ⟨false,
  128021302308411983788216245321346938692543034223908408845131287495903417876⟩ ⟨false, 0⟩ ⟨false,
  227538269001737348551508184051532758595481095555173350630420974294948170920⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1612_1200 : bothSeg evalE (oGrid.idx 1612) (oGrid.dm 1612) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1612) oGrid.kl oGrid.kr 400 1200 ⟨false,
  227538269001737348551508184051532758595481095555173350630420974294948170920⟩ ⟨false, 0⟩ ⟨false,
  370236142727925214238046320143233253816915240906966932525538310769109229474⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1612_1600 : bothSeg evalE (oGrid.idx 1612) (oGrid.dm 1612) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1612) oGrid.kl oGrid.kr 400 1600 ⟨false,
  370236142727925214238046320143233253816915240906966932525538310769109229474⟩ ⟨false, 0⟩ ⟨false,
  559680028062292142236512225510146798020340019272175247242922052303331496886⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1612_2000 : bothSeg evalE (oGrid.idx 1612) (oGrid.dm 1612) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1612) oGrid.kl oGrid.kr 400 2000 ⟨false,
  559680028062292142236512225510146798020340019272175247242922052303331496886⟩ ⟨false, 0⟩ ⟨false,
  794910218089566810033352064959422088703274473288472747986026418073525115322⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1612_2400 : bothLoop evalE (oGrid.idx 1612) (oGrid.dm 1612) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1612) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  794910218089566810033352064959422088703274473288472747986026418073525115322⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1612 : oGrid.row evalE 1612 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1612_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1612_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1612_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1612_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1612_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1612_2000).1
    (bothLoop_sound b_1612_2400).1))))))

theorem n_row_1612 : nGrid.row evalE 1612 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1612_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1612_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1612_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1612_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1612_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1612_2000).2 (bothLoop_sound b_1612_2400).2))))))

theorem b_1613_0 : bothSeg evalE (oGrid.idx 1613) (oGrid.dm 1613) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1613) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  61336681950123986062583149829366283935252883482990705734269566734993141886⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1613_400 : bothSeg evalE (oGrid.idx 1613) (oGrid.dm 1613) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1613) oGrid.kl oGrid.kr 400 400 ⟨false,
  61336681950123986062583149829366283935252883482990705734269566734993141886⟩ ⟨false, 0⟩ ⟨false,
  128087709508531696559318788754896013907795203250218356625753601513916609092⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1613_800 : bothSeg evalE (oGrid.idx 1613) (oGrid.dm 1613) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1613) oGrid.kl oGrid.kr 400 800 ⟨false,
  128087709508531696559318788754896013907795203250218356625753601513916609092⟩ ⟨false, 0⟩ ⟨false,
  227946649601367916059659302683315238361584742037024860144491318838483986032⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1613_1200 : bothSeg evalE (oGrid.idx 1613) (oGrid.dm 1613) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1613) oGrid.kl oGrid.kr 400 1200 ⟨false,
  227946649601367916059659302683315238361584742037024860144491318838483986032⟩ ⟨false, 0⟩ ⟨false,
  370948725143291573429174476884104793149445341555717224549606418533413713648⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1613_1600 : bothSeg evalE (oGrid.idx 1613) (oGrid.dm 1613) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1613) oGrid.kl oGrid.kr 400 1600 ⟨false,
  370948725143291573429174476884104793149445341555717224549606418533413713648⟩ ⟨false, 0⟩ ⟨false,
  560661909816435644920698014637567290864226315427850162165234657370348997142⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1613_2000 : bothSeg evalE (oGrid.idx 1613) (oGrid.dm 1613) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1613) oGrid.kl oGrid.kr 400 2000 ⟨false,
  560661909816435644920698014637567290864226315427850162165234657370348997142⟩ ⟨false, 0⟩ ⟨false,
  796132803176400394918353210720105358952532737275726041785283060149851532138⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1613_2400 : bothLoop evalE (oGrid.idx 1613) (oGrid.dm 1613) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1613) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  796132803176400394918353210720105358952532737275726041785283060149851532138⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1613 : oGrid.row evalE 1613 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1613_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1613_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1613_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1613_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1613_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1613_2000).1
    (bothLoop_sound b_1613_2400).1))))))

theorem n_row_1613 : nGrid.row evalE 1613 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1613_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1613_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1613_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1613_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1613_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1613_2000).2 (bothLoop_sound b_1613_2400).2))))))

theorem b_1614_0 : bothSeg evalE (oGrid.idx 1614) (oGrid.dm 1614) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1614) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  61119479067727360192880430253659506090974163434548424922140179391835460468⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1614_400 : bothSeg evalE (oGrid.idx 1614) (oGrid.dm 1614) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1614) oGrid.kl oGrid.kr 400 400 ⟨false,
  61119479067727360192880430253659506090974163434548424922140179391835460468⟩ ⟨false, 0⟩ ⟨false,
  128171494149956730725693575176451433580178946743029392864506318886413687698⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1614_800 : bothSeg evalE (oGrid.idx 1614) (oGrid.dm 1614) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1614) oGrid.kl oGrid.kr 400 800 ⟨false,
  128171494149956730725693575176451433580178946743029392864506318886413687698⟩ ⟨false, 0⟩ ⟨false,
  228372343433882122907860271047005884665241570902944106079051236800230393694⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1614_1200 : bothSeg evalE (oGrid.idx 1614) (oGrid.dm 1614) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1614) oGrid.kl oGrid.kr 400 1200 ⟨false,
  228372343433882122907860271047005884665241570902944106079051236800230393694⟩ ⟨false, 0⟩ ⟨false,
  371678597637323698218127124791191871158123136111838047113628740377816582940⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1614_1600 : bothSeg evalE (oGrid.idx 1614) (oGrid.dm 1614) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1614) oGrid.kl oGrid.kr 400 1600 ⟨false,
  371678597637323698218127124791191871158123136111838047113628740377816582940⟩ ⟨false, 0⟩ ⟨false,
  561661088935744884509200101511967323790195065504418520617749965275472919420⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1614_2000 : bothSeg evalE (oGrid.idx 1614) (oGrid.dm 1614) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1614) oGrid.kl oGrid.kr 400 2000 ⟨false,
  561661088935744884509200101511967323790195065504418520617749965275472919420⟩ ⟨false, 0⟩ ⟨false,
  797372710835852971012974771653190421270963562472903235620763800608863480848⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1614_2400 : bothLoop evalE (oGrid.idx 1614) (oGrid.dm 1614) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1614) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  797372710835852971012974771653190421270963562472903235620763800608863480848⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1614 : oGrid.row evalE 1614 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1614_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1614_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1614_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1614_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1614_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1614_2000).1
    (bothLoop_sound b_1614_2400).1))))))

theorem n_row_1614 : nGrid.row evalE 1614 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1614_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1614_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1614_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1614_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1614_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1614_2000).2 (bothLoop_sound b_1614_2400).2))))))

theorem b_1615_0 : bothSeg evalE (oGrid.idx 1615) (oGrid.dm 1615) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1615) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  60915017424165208593457770839136357259735405869413024111670504369826847620⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1615_400 : bothSeg evalE (oGrid.idx 1615) (oGrid.dm 1615) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1615) oGrid.kl oGrid.kr 400 400 ⟨false,
  60915017424165208593457770839136357259735405869413024111670504369826847620⟩ ⟨false, 0⟩ ⟨false,
  128272801666874846909361728095825906943950637345072077902501714087277898694⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1615_800 : bothSeg evalE (oGrid.idx 1615) (oGrid.dm 1615) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1615) oGrid.kl oGrid.kr 400 800 ⟨false,
  128272801666874846909361728095825906943950637345072077902501714087277898694⟩ ⟨false, 0⟩ ⟨false,
  228815495963647585456923370837396528430596703488810270787462746928841642754⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1615_1200 : bothSeg evalE (oGrid.idx 1615) (oGrid.dm 1615) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1615) oGrid.kl oGrid.kr 400 1200 ⟨false,
  228815495963647585456923370837396528430596703488810270787462746928841642754⟩ ⟨false, 0⟩ ⟨false,
  372425905653448862280316193571088187622460437840079519771444582048687627830⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1615_1600 : bothSeg evalE (oGrid.idx 1615) (oGrid.dm 1615) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1615) oGrid.kl oGrid.kr 400 1600 ⟨false,
  372425905653448862280316193571088187622460437840079519771444582048687627830⟩ ⟨false, 0⟩ ⟨false,
  562677710816930704544610499705878439348384756466840244351284291014494497808⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1615_2000 : bothSeg evalE (oGrid.idx 1615) (oGrid.dm 1615) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1615) oGrid.kl oGrid.kr 400 2000 ⟨false,
  562677710816930704544610499705878439348384756466840244351284291014494497808⟩ ⟨false, 0⟩ ⟨false,
  798630086412943547749631080624958247702054425068438323577496710489014983046⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1615_2400 : bothLoop evalE (oGrid.idx 1615) (oGrid.dm 1615) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1615) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  798630086412943547749631080624958247702054425068438323577496710489014983046⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1615 : oGrid.row evalE 1615 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1615_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1615_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1615_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1615_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1615_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1615_2000).1
    (bothLoop_sound b_1615_2400).1))))))

theorem n_row_1615 : nGrid.row evalE 1615 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1615_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1615_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1615_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1615_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1615_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1615_2000).2 (bothLoop_sound b_1615_2400).2))))))

theorem b_1616_0 : bothSeg evalE (oGrid.idx 1616) (oGrid.dm 1616) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1616) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  60723610365184509668981309568258116110434918493384793759224658860911499482⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1616_400 : bothSeg evalE (oGrid.idx 1616) (oGrid.dm 1616) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1616) oGrid.kl oGrid.kr 400 400 ⟨false,
  60723610365184509668981309568258116110434918493384793759224658860911499482⟩ ⟨false, 0⟩ ⟨false,
  128391751069590935628393696088582808733574537860148301766042696611255098590⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1616_800 : bothSeg evalE (oGrid.idx 1616) (oGrid.dm 1616) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1616) oGrid.kl oGrid.kr 400 800 ⟨false,
  128391751069590935628393696088582808733574537860148301766042696611255098590⟩ ⟨false, 0⟩ ⟨false,
  229276226231160702582323678333280375749203276124504463662005257847437559378⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1616_1200 : bothSeg evalE (oGrid.idx 1616) (oGrid.dm 1616) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1616) oGrid.kl oGrid.kr 400 1200 ⟨false,
  229276226231160702582323678333280375749203276124504463662005257847437559378⟩ ⟨false, 0⟩ ⟨false,
  373190768211301740448638208002461227395670732710791160919022253170617018980⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1616_1600 : bothSeg evalE (oGrid.idx 1616) (oGrid.dm 1616) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1616) oGrid.kl oGrid.kr 400 1600 ⟨false,
  373190768211301740448638208002461227395670732710791160919022253170617018980⟩ ⟨false, 0⟩ ⟨false,
  563711894433001082605999558463254740529707747209292259569602707317647478644⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1616_2000 : bothSeg evalE (oGrid.idx 1616) (oGrid.dm 1616) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1616) oGrid.kl oGrid.kr 400 2000 ⟨false,
  563711894433001082605999558463254740529707747209292259569602707317647478644⟩ ⟨false, 0⟩ ⟨false,
  799905048829058612961400613559075110071865768649383701769613773780087625332⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1616_2400 : bothLoop evalE (oGrid.idx 1616) (oGrid.dm 1616) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1616) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  799905048829058612961400613559075110071865768649383701769613773780087625332⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1616 : oGrid.row evalE 1616 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1616_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1616_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1616_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1616_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1616_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1616_2000).1
    (bothLoop_sound b_1616_2400).1))))))

theorem n_row_1616 : nGrid.row evalE 1616 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1616_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1616_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1616_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1616_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1616_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1616_2000).2 (bothLoop_sound b_1616_2400).2))))))

theorem b_1617_0 : bothSeg evalE (oGrid.idx 1617) (oGrid.dm 1617) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1617) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  60545541628088889114758947134217364213805725912175205531262255139222529284⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1617_400 : bothSeg evalE (oGrid.idx 1617) (oGrid.dm 1617) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1617) oGrid.kl oGrid.kr 400 400 ⟨false,
  60545541628088889114758947134217364213805725912175205531262255139222529284⟩ ⟨false, 0⟩ ⟨false,
  128528434521115725612234644130993915836581449902212816585923083681072645686⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1617_800 : bothSeg evalE (oGrid.idx 1617) (oGrid.dm 1617) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1617) oGrid.kl oGrid.kr 400 800 ⟨false,
  128528434521115725612234644130993915836581449902212816585923083681072645686⟩ ⟨false, 0⟩ ⟨false,
  229754626429635256496473467736425557057779380288457009975131377145711091838⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1617_1200 : bothSeg evalE (oGrid.idx 1617) (oGrid.dm 1617) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1617) oGrid.kl oGrid.kr 400 1200 ⟨false,
  229754626429635256496473467736425557057779380288457009975131377145711091838⟩ ⟨false, 0⟩ ⟨false,
  373973277483312822999431244535233840548287988088827186351915279693649113074⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1617_1600 : bothSeg evalE (oGrid.idx 1617) (oGrid.dm 1617) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1617) oGrid.kl oGrid.kr 400 1600 ⟨false,
  373973277483312822999431244535233840548287988088827186351915279693649113074⟩ ⟨false, 0⟩ ⟨false,
  564763731909849397542577724487646836870106038245735102140862852898450215040⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1617_2000 : bothSeg evalE (oGrid.idx 1617) (oGrid.dm 1617) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1617) oGrid.kl oGrid.kr 400 2000 ⟨false,
  564763731909849397542577724487646836870106038245735102140862852898450215040⟩ ⟨false, 0⟩ ⟨false,
  801197690158540323637805137308635923590133772746169586419158932057118676714⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1617_2400 : bothLoop evalE (oGrid.idx 1617) (oGrid.dm 1617) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1617) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  801197690158540323637805137308635923590133772746169586419158932057118676714⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1617 : oGrid.row evalE 1617 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1617_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1617_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1617_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1617_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1617_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1617_2000).1
    (bothLoop_sound b_1617_2400).1))))))

theorem n_row_1617 : nGrid.row evalE 1617 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1617_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1617_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1617_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1617_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1617_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1617_2000).2 (bothLoop_sound b_1617_2400).2))))))

theorem b_1618_0 : bothSeg evalE (oGrid.idx 1618) (oGrid.dm 1618) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1618) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  60381075782460039863111823696751351648555931683291725641183803084899435492⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1618_400 : bothSeg evalE (oGrid.idx 1618) (oGrid.dm 1618) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1618) oGrid.kl oGrid.kr 400 400 ⟨false,
  60381075782460039863111823696751351648555931683291725641183803084899435492⟩ ⟨false, 0⟩ ⟨false,
  128682923996943530653856990136252611685438919598037489391960048366392764770⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1618_800 : bothSeg evalE (oGrid.idx 1618) (oGrid.dm 1618) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1618) oGrid.kl oGrid.kr 400 800 ⟨false,
  128682923996943530653856990136252611685438919598037489391960048366392764770⟩ ⟨false, 0⟩ ⟨false,
  230250768564780052482639129557190844874213970993463235381234715839439637804⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1618_1200 : bothSeg evalE (oGrid.idx 1618) (oGrid.dm 1618) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1618) oGrid.kl oGrid.kr 400 1200 ⟨false,
  230250768564780052482639129557190844874213970993463235381234715839439637804⟩ ⟨false, 0⟩ ⟨false,
  374773505454485869258177368141661619253844262592824001348155416856733178172⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1618_1600 : bothSeg evalE (oGrid.idx 1618) (oGrid.dm 1618) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1618) oGrid.kl oGrid.kr 400 1600 ⟨false,
  374773505454485869258177368141661619253844262592824001348155416856733178172⟩ ⟨false, 0⟩ ⟨false,
  565833295186031736235943745953922444719463283029590190043475410147635664932⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1618_2000 : bothSeg evalE (oGrid.idx 1618) (oGrid.dm 1618) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1618) oGrid.kl oGrid.kr 400 2000 ⟨false,
  565833295186031736235943745953922444719463283029590190043475410147635664932⟩ ⟨false, 0⟩ ⟨false,
  802508082288463736245727094629981944940470422810165414653919490188352106164⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1618_2400 : bothLoop evalE (oGrid.idx 1618) (oGrid.dm 1618) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1618) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  802508082288463736245727094629981944940470422810165414653919490188352106164⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1618 : oGrid.row evalE 1618 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1618_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1618_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1618_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1618_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1618_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1618_2000).1
    (bothLoop_sound b_1618_2400).1))))))

theorem n_row_1618 : nGrid.row evalE 1618 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1618_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1618_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1618_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1618_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1618_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1618_2000).2 (bothLoop_sound b_1618_2400).2))))))

theorem b_1619_0 : bothSeg evalE (oGrid.idx 1619) (oGrid.dm 1619) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1619) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  60230450032322280566246867668381872768161214514346678853986554553260202602⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1619_400 : bothSeg evalE (oGrid.idx 1619) (oGrid.dm 1619) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1619) oGrid.kl oGrid.kr 400 400 ⟨false,
  60230450032322280566246867668381872768161214514346678853986554553260202602⟩ ⟨false, 0⟩ ⟨false,
  128855267707143991073654179402351673472250265508911395731191978256443236360⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1619_800 : bothSeg evalE (oGrid.idx 1619) (oGrid.dm 1619) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1619) oGrid.kl oGrid.kr 400 800 ⟨false,
  128855267707143991073654179402351673472250265508911395731191978256443236360⟩ ⟨false, 0⟩ ⟨false,
  230764700876890553614247634775350771415465852314825415670376431997846934590⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1619_1200 : bothSeg evalE (oGrid.idx 1619) (oGrid.dm 1619) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1619) oGrid.kl oGrid.kr 400 1200 ⟨false,
  230764700876890553614247634775350771415465852314825415670376431997846934590⟩ ⟨false, 0⟩ ⟨false,
  375591500344489356597846294784715426640523590816717491370059152056289623204⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1619_1600 : bothSeg evalE (oGrid.idx 1619) (oGrid.dm 1619) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1619) oGrid.kl oGrid.kr 400 1600 ⟨false,
  375591500344489356597846294784715426640523590816717491370059152056289623204⟩ ⟨false, 0⟩ ⟨false,
  566920632434858195963629988622318907506740776062809372286821249523315574052⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1619_2000 : bothSeg evalE (oGrid.idx 1619) (oGrid.dm 1619) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1619) oGrid.kl oGrid.kr 400 2000 ⟨false,
  566920632434858195963629988622318907506740776062809372286821249523315574052⟩ ⟨false, 0⟩ ⟨false,
  803836273340728032688324682605821479615727742787060089550394816257367422856⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1619_2400 : bothLoop evalE (oGrid.idx 1619) (oGrid.dm 1619) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1619) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  803836273340728032688324682605821479615727742787060089550394816257367422856⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1619 : oGrid.row evalE 1619 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1619_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1619_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1619_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1619_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1619_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1619_2000).1
    (bothLoop_sound b_1619_2400).1))))))

theorem n_row_1619 : nGrid.row evalE 1619 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1619_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1619_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1619_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1619_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1619_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1619_2000).2 (bothLoop_sound b_1619_2400).2))))))

end SandierSerfaty.CertData.Box
