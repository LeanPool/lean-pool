/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1428–1439

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1428_0 : bothSeg evalE (oGrid.idx 1428) (oGrid.dm 1428) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1428) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  27274670733334912914851107245446697474409396196398146822242736078812008996⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1428_400 : bothSeg evalE (oGrid.idx 1428) (oGrid.dm 1428) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1428) oGrid.kl oGrid.kr 400 400 ⟨false,
  27274670733334912914851107245446697474409396196398146822242736078812008996⟩ ⟨false, 0⟩ ⟨false,
  77866489342358861781825754465768231268621503657683130324954093355445145110⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1428_800 : bothSeg evalE (oGrid.idx 1428) (oGrid.dm 1428) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1428) oGrid.kl oGrid.kr 400 800 ⟨false,
  77866489342358861781825754465768231268621503657683130324954093355445145110⟩ ⟨false, 0⟩ ⟨false,
  139065345399983618433529130788222146499820417226710183817789943151402431946⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1428_1200 : bothSeg evalE (oGrid.idx 1428) (oGrid.dm 1428) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1428) oGrid.kl oGrid.kr 400 1200 ⟨false,
  139065345399983618433529130788222146499820417226710183817789943151402431946⟩ ⟨false, 0⟩ ⟨false,
  225423430927823391691224425360211717158749644766621661347653047821577483788⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1428_1600 : bothSeg evalE (oGrid.idx 1428) (oGrid.dm 1428) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1428) oGrid.kl oGrid.kr 400 1600 ⟨false,
  225423430927823391691224425360211717158749644766621661347653047821577483788⟩ ⟨false, 0⟩ ⟨false,
  365494263195726702853059915277952721814497426755363368883751661916072049228⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1428_2000 : bothSeg evalE (oGrid.idx 1428) (oGrid.dm 1428) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1428) oGrid.kl oGrid.kr 400 2000 ⟨false,
  365494263195726702853059915277952721814497426755363368883751661916072049228⟩ ⟨false, 0⟩ ⟨false,
  556922232144216310479598624868824259224707539580131737276830020323393131546⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1428_2400 : bothLoop evalE (oGrid.idx 1428) (oGrid.dm 1428) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1428) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  556922232144216310479598624868824259224707539580131737276830020323393131546⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1428 : oGrid.row evalE 1428 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1428_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1428_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1428_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1428_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1428_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1428_2000).1
    (bothLoop_sound b_1428_2400).1))))))

theorem n_row_1428 : nGrid.row evalE 1428 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1428_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1428_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1428_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1428_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1428_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1428_2000).2 (bothLoop_sound b_1428_2400).2))))))

theorem b_1429_0 : bothSeg evalE (oGrid.idx 1429) (oGrid.dm 1429) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1429) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  27698734342424401479795579461535528963361048499854286495709831491402801532⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1429_400 : bothSeg evalE (oGrid.idx 1429) (oGrid.dm 1429) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1429) oGrid.kl oGrid.kr 400 400 ⟨false,
  27698734342424401479795579461535528963361048499854286495709831491402801532⟩ ⟨false, 0⟩ ⟨false,
  78761767150774561165037660118969295808788587888123189649975309167152430256⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1429_800 : bothSeg evalE (oGrid.idx 1429) (oGrid.dm 1429) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1429) oGrid.kl oGrid.kr 400 800 ⟨false,
  78761767150774561165037660118969295808788587888123189649975309167152430256⟩ ⟨false, 0⟩ ⟨false,
  139918136130643529074671040508179113104870163283488758486818032161081226232⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1429_1200 : bothSeg evalE (oGrid.idx 1429) (oGrid.dm 1429) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1429) oGrid.kl oGrid.kr 400 1200 ⟨false,
  139918136130643529074671040508179113104870163283488758486818032161081226232⟩ ⟨false, 0⟩ ⟨false,
  226583946286747139172718697382591100930441295409574921047508286331290255666⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1429_1600 : bothSeg evalE (oGrid.idx 1429) (oGrid.dm 1429) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1429) oGrid.kl oGrid.kr 400 1600 ⟨false,
  226583946286747139172718697382591100930441295409574921047508286331290255666⟩ ⟨false, 0⟩ ⟨false,
  366921839722050431581705246286661084126766566279077344225371431530553017142⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1429_2000 : bothSeg evalE (oGrid.idx 1429) (oGrid.dm 1429) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1429) oGrid.kl oGrid.kr 400 2000 ⟨false,
  366921839722050431581705246286661084126766566279077344225371431530553017142⟩ ⟨false, 0⟩ ⟨false,
  558584915975906000641505831444484570932039783208540695646636762971509384194⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1429_2400 : bothLoop evalE (oGrid.idx 1429) (oGrid.dm 1429) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1429) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  558584915975906000641505831444484570932039783208540695646636762971509384194⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1429 : oGrid.row evalE 1429 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1429_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1429_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1429_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1429_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1429_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1429_2000).1
    (bothLoop_sound b_1429_2400).1))))))

theorem n_row_1429 : nGrid.row evalE 1429 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1429_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1429_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1429_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1429_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1429_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1429_2000).2 (bothLoop_sound b_1429_2400).2))))))

theorem b_1430_0 : bothSeg evalE (oGrid.idx 1430) (oGrid.dm 1430) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1430) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  28123364286175395290747677397377970707750995722549574649536954528866575862⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1430_400 : bothSeg evalE (oGrid.idx 1430) (oGrid.dm 1430) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1430) oGrid.kl oGrid.kr 400 400 ⟨false,
  28123364286175395290747677397377970707750995722549574649536954528866575862⟩ ⟨false, 0⟩ ⟨false,
  79657124662798063079344485573252589391486936350826052933156325768813807530⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1430_800 : bothSeg evalE (oGrid.idx 1430) (oGrid.dm 1430) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1430) oGrid.kl oGrid.kr 400 800 ⟨false,
  79657124662798063079344485573252589391486936350826052933156325768813807530⟩ ⟨false, 0⟩ ⟨false,
  140769975437762734031045333092677425478536034866266698338032101052688966012⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1430_1200 : bothSeg evalE (oGrid.idx 1430) (oGrid.dm 1430) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1430) oGrid.kl oGrid.kr 400 1200 ⟨false,
  140769975437762734031045333092677425478536034866266698338032101052688966012⟩ ⟨false, 0⟩ ⟨false,
  227743547969480802253647937517052210735940858656219022119937284935754345216⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1430_1600 : bothSeg evalE (oGrid.idx 1430) (oGrid.dm 1430) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1430) oGrid.kl oGrid.kr 400 1600 ⟨false,
  227743547969480802253647937517052210735940858656219022119937284935754345216⟩ ⟨false, 0⟩ ⟨false,
  368348520147558431176363263765926437756946927205979686015411623717506747194⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1430_2000 : bothSeg evalE (oGrid.idx 1430) (oGrid.dm 1430) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1430) oGrid.kl oGrid.kr 400 2000 ⟨false,
  368348520147558431176363263765926437756946927205979686015411623717506747194⟩ ⟨false, 0⟩ ⟨false,
  560246739704975837431514912785931496370096630210346600678121931646048451616⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1430_2400 : bothLoop evalE (oGrid.idx 1430) (oGrid.dm 1430) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1430) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  560246739704975837431514912785931496370096630210346600678121931646048451616⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1430 : oGrid.row evalE 1430 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1430_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1430_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1430_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1430_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1430_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1430_2000).1
    (bothLoop_sound b_1430_2400).1))))))

theorem n_row_1430 : nGrid.row evalE 1430 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1430_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1430_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1430_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1430_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1430_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1430_2000).2 (bothLoop_sound b_1430_2400).2))))))

theorem b_1431_0 : bothSeg evalE (oGrid.idx 1431) (oGrid.dm 1431) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1431) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  28548578092092024679858670930885173876898370066796471603914974929859021260⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1431_400 : bothSeg evalE (oGrid.idx 1431) (oGrid.dm 1431) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1431) oGrid.kl oGrid.kr 400 400 ⟨false,
  28548578092092024679858670930885173876898370066796471603914974929859021260⟩ ⟨false, 0⟩ ⟨false,
  80552415369007674706688200903856183463039574910158700068870682219911721072⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1431_800 : bothSeg evalE (oGrid.idx 1431) (oGrid.dm 1431) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1431) oGrid.kl oGrid.kr 400 800 ⟨false,
  80552415369007674706688200903856183463039574910158700068870682219911721072⟩ ⟨false, 0⟩ ⟨false,
  141620871743147611464078267564059595357099279302248311383571759767140888144⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1431_1200 : bothSeg evalE (oGrid.idx 1431) (oGrid.dm 1431) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1431) oGrid.kl oGrid.kr 400 1200 ⟨false,
  141620871743147611464078267564059595357099279302248311383571759767140888144⟩ ⟨false, 0⟩ ⟨false,
  228902239718089209834397037055670516416575271978546402038066435683214395566⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1431_1600 : bothSeg evalE (oGrid.idx 1431) (oGrid.dm 1431) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1431) oGrid.kl oGrid.kr 400 1600 ⟨false,
  228902239718089209834397037055670516416575271978546402038066435683214395566⟩ ⟨false, 0⟩ ⟨false,
  369774308148356694882658971586085555707591023717613321230685104879396883658⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1431_2000 : bothSeg evalE (oGrid.idx 1431) (oGrid.dm 1431) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1431) oGrid.kl oGrid.kr 400 2000 ⟨false,
  369774308148356694882658971586085555707591023717613321230685104879396883658⟩ ⟨false, 0⟩ ⟨false,
  561907706941565200862440871443157636344422986716708944469582794781247702742⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1431_2400 : bothLoop evalE (oGrid.idx 1431) (oGrid.dm 1431) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1431) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  561907706941565200862440871443157636344422986716708944469582794781247702742⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1431 : oGrid.row evalE 1431 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1431_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1431_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1431_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1431_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1431_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1431_2000).1
    (bothLoop_sound b_1431_2400).1))))))

theorem n_row_1431 : nGrid.row evalE 1431 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1431_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1431_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1431_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1431_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1431_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1431_2000).2 (bothLoop_sound b_1431_2400).2))))))

theorem b_1432_0 : bothSeg evalE (oGrid.idx 1432) (oGrid.dm 1432) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1432) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  28974389509483843736066207891995970031116886605643875847407343466733327508⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1432_400 : bothSeg evalE (oGrid.idx 1432) (oGrid.dm 1432) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1432) oGrid.kl oGrid.kr 400 400 ⟨false,
  28974389509483843736066207891995970031116886605643875847407343466733327508⟩ ⟨false, 0⟩ ⟨false,
  81447488794463897274921237804293866695489471341370643893915349162833536564⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1432_800 : bothSeg evalE (oGrid.idx 1432) (oGrid.dm 1432) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1432) oGrid.kl oGrid.kr 400 800 ⟨false,
  81447488794463897274921237804293866695489471341370643893915349162833536564⟩ ⟨false, 0⟩ ⟨false,
  142470800292273618045099531526172226689851198185304914054034611333006550434⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1432_1200 : bothSeg evalE (oGrid.idx 1432) (oGrid.dm 1432) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1432) oGrid.kl oGrid.kr 400 1200 ⟨false,
  142470800292273618045099531526172226689851198185304914054034611333006550434⟩ ⟨false, 0⟩ ⟨false,
  230059990496660720724190357084874206652192528250081433522157283146461229536⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1432_1600 : bothSeg evalE (oGrid.idx 1432) (oGrid.dm 1432) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1432) oGrid.kl oGrid.kr 400 1600 ⟨false,
  230059990496660720724190357084874206652192528250081433522157283146461229536⟩ ⟨false, 0⟩ ⟨false,
  371199172622695264282654453190018620899017979862526861282695020773932717278⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1432_2000 : bothSeg evalE (oGrid.idx 1432) (oGrid.dm 1432) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1432) oGrid.kl oGrid.kr 400 2000 ⟨false,
  371199172622695264282654453190018620899017979862526861282695020773932717278⟩ ⟨false, 0⟩ ⟨false,
  563567786518042360922117171788808562764853109225971514512673574549821609854⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1432_2400 : bothLoop evalE (oGrid.idx 1432) (oGrid.dm 1432) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1432) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  563567786518042360922117171788808562764853109225971514512673574549821609854⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1432 : oGrid.row evalE 1432 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1432_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1432_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1432_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1432_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1432_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1432_2000).1
    (bothLoop_sound b_1432_2400).1))))))

theorem n_row_1432 : nGrid.row evalE 1432 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1432_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1432_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1432_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1432_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1432_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1432_2000).2 (bothLoop_sound b_1432_2400).2))))))

theorem b_1433_0 : bothSeg evalE (oGrid.idx 1433) (oGrid.dm 1433) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1433) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  29400813529209394406088874061381157335263739930385274045358128531847128170⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1433_400 : bothSeg evalE (oGrid.idx 1433) (oGrid.dm 1433) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1433) oGrid.kl oGrid.kr 400 400 ⟨false,
  29400813529209394406088874061381157335263739930385274045358128531847128170⟩ ⟨false, 0⟩ ⟨false,
  82342187259627951457917913015272097056165118059494106606554654675647439360⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1433_800 : bothSeg evalE (oGrid.idx 1433) (oGrid.dm 1433) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1433) oGrid.kl oGrid.kr 400 800 ⟨false,
  82342187259627951457917913015272097056165118059494106606554654675647439360⟩ ⟨false, 0⟩ ⟨false,
  143319731492439415887736944390612121398110759803661570273383824393545513734⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1433_1200 : bothSeg evalE (oGrid.idx 1433) (oGrid.dm 1433) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1433) oGrid.kl oGrid.kr 400 1200 ⟨false,
  143319731492439415887736944390612121398110759803661570273383824393545513734⟩ ⟨false, 0⟩ ⟨false,
  231216764653413966127662411205656255541859196742155054755980779058647792116⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1433_1600 : bothSeg evalE (oGrid.idx 1433) (oGrid.dm 1433) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1433) oGrid.kl oGrid.kr 400 1600 ⟨false,
  231216764653413966127662411205656255541859196742155054755980779058647792116⟩ ⟨false, 0⟩ ⟨false,
  372623077853074783654707604646831713700582401699720730463626176971165879314⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1433_2000 : bothSeg evalE (oGrid.idx 1433) (oGrid.dm 1433) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1433) oGrid.kl oGrid.kr 400 2000 ⟨false,
  372623077853074783654707604646831713700582401699720730463626176971165879314⟩ ⟨false, 0⟩ ⟨false,
  565226942651110952135872678522423612008718871577901389623939442705455662104⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1433_2400 : bothLoop evalE (oGrid.idx 1433) (oGrid.dm 1433) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1433) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  565226942651110952135872678522423612008718871577901389623939442705455662104⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1433 : oGrid.row evalE 1433 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1433_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1433_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1433_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1433_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1433_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1433_2000).1
    (bothLoop_sound b_1433_2400).1))))))

theorem n_row_1433 : nGrid.row evalE 1433 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1433_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1433_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1433_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1433_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1433_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1433_2000).2 (bothLoop_sound b_1433_2400).2))))))

theorem b_1434_0 : bothSeg evalE (oGrid.idx 1434) (oGrid.dm 1434) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1434) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  29827870712392991738276525306354815934392995890603207265794600274182831332⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1434_400 : bothSeg evalE (oGrid.idx 1434) (oGrid.dm 1434) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1434) oGrid.kl oGrid.kr 400 400 ⟨false,
  29827870712392991738276525306354815934392995890603207265794600274182831332⟩ ⟨false, 0⟩ ⟨false,
  83236352077234951673463648376835912134232985576236711531512654239799426326⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1434_800 : bothSeg evalE (oGrid.idx 1434) (oGrid.dm 1434) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1434) oGrid.kl oGrid.kr 400 800 ⟨false,
  83236352077234951673463648376835912134232985576236711531512654239799426326⟩ ⟨false, 0⟩ ⟨false,
  144167674530105788533884355681434035469187717791117935160846565504265137150⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1434_1200 : bothSeg evalE (oGrid.idx 1434) (oGrid.dm 1434) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1434) oGrid.kl oGrid.kr 400 1200 ⟨false,
  144167674530105788533884355681434035469187717791117935160846565504265137150⟩ ⟨false, 0⟩ ⟨false,
  232372564805971656721529334915420175067589111387611964521814173392286397702⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1434_1600 : bothSeg evalE (oGrid.idx 1434) (oGrid.dm 1434) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1434) oGrid.kl oGrid.kr 400 1600 ⟨false,
  232372564805971656721529334915420175067589111387611964521814173392286397702⟩ ⟨false, 0⟩ ⟨false,
  374046026391520119157235026472517464695137435492286043028274379311680825306⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1434_2000 : bothSeg evalE (oGrid.idx 1434) (oGrid.dm 1434) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1434) oGrid.kl oGrid.kr 400 2000 ⟨false,
  374046026391520119157235026472517464695137435492286043028274379311680825306⟩ ⟨false, 0⟩ ⟨false,
  566885177827083512947359316107689234919643571418880714641185047079534939478⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1434_2400 : bothLoop evalE (oGrid.idx 1434) (oGrid.dm 1434) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1434) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  566885177827083512947359316107689234919643571418880714641185047079534939478⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1434 : oGrid.row evalE 1434 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1434_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1434_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1434_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1434_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1434_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1434_2000).1
    (bothLoop_sound b_1434_2400).1))))))

theorem n_row_1434 : nGrid.row evalE 1434 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1434_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1434_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1434_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1434_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1434_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1434_2000).2 (bothLoop_sound b_1434_2400).2))))))

theorem b_1435_0 : bothSeg evalE (oGrid.idx 1435) (oGrid.dm 1435) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1435) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  30255582160718495528719405377530887498673047801930020988421143210840845768⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1435_400 : bothSeg evalE (oGrid.idx 1435) (oGrid.dm 1435) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1435) oGrid.kl oGrid.kr 400 400 ⟨false,
  30255582160718495528719405377530887498673047801930020988421143210840845768⟩ ⟨false, 0⟩ ⟨false,
  84129826557978105319805632457392801808345108835841282242721401246576475774⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1435_800 : bothSeg evalE (oGrid.idx 1435) (oGrid.dm 1435) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1435) oGrid.kl oGrid.kr 400 800 ⟨false,
  84129826557978105319805632457392801808345108835841282242721401246576475774⟩ ⟨false, 0⟩ ⟨false,
  145014585945876129070632656817637790235263577812822463837017621543361553988⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1435_1200 : bothSeg evalE (oGrid.idx 1435) (oGrid.dm 1435) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1435) oGrid.kl oGrid.kr 400 1200 ⟨false,
  145014585945876129070632656817637790235263577812822463837017621543361553988⟩ ⟨false, 0⟩ ⟨false,
  233527340776898213190074117489833561030396369897047176211865754899993769454⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1435_1600 : bothSeg evalE (oGrid.idx 1435) (oGrid.dm 1435) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1435) oGrid.kl oGrid.kr 400 1600 ⟨false,
  233527340776898213190074117489833561030396369897047176211865754899993769454⟩ ⟨false, 0⟩ ⟨false,
  375467967995117801705028303531360965909564716828543189887184072797586682488⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1435_2000 : bothSeg evalE (oGrid.idx 1435) (oGrid.dm 1435) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1435) oGrid.kl oGrid.kr 400 2000 ⟨false,
  375467967995117801705028303531360965909564716828543189887184072797586682488⟩ ⟨false, 0⟩ ⟨false,
  568542441737418848786701923156072803908557732165396408717299487731775031086⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1435_2400 : bothLoop evalE (oGrid.idx 1435) (oGrid.dm 1435) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1435) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  568542441737418848786701923156072803908557732165396408717299487731775031086⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1435 : oGrid.row evalE 1435 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1435_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1435_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1435_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1435_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1435_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1435_2000).1
    (bothLoop_sound b_1435_2400).1))))))

theorem n_row_1435 : nGrid.row evalE 1435 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1435_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1435_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1435_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1435_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1435_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1435_2000).2 (bothLoop_sound b_1435_2400).2))))))

theorem b_1436_0 : bothSeg evalE (oGrid.idx 1436) (oGrid.dm 1436) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1436) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  30683967637046032409336396495176577487084351006188617288717257207713001070⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1436_400 : bothSeg evalE (oGrid.idx 1436) (oGrid.dm 1436) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1436) oGrid.kl oGrid.kr 400 400 ⟨false,
  30683967637046032409336396495176577487084351006188617288717257207713001070⟩ ⟨false, 0⟩ ⟨false,
  85022439542570143813406703532792312129705666283750735368799842365570706180⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1436_800 : bothSeg evalE (oGrid.idx 1436) (oGrid.dm 1436) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1436) oGrid.kl oGrid.kr 400 800 ⟨false,
  85022439542570143813406703532792312129705666283750735368799842365570706180⟩ ⟨false, 0⟩ ⟨false,
  145860463970507699165582793898290352964894705569374280724129342991981561484⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1436_1200 : bothSeg evalE (oGrid.idx 1436) (oGrid.dm 1436) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1436) oGrid.kl oGrid.kr 400 1200 ⟨false,
  145860463970507699165582793898290352964894705569374280724129342991981561484⟩ ⟨false, 0⟩ ⟨false,
  234681083697957026137370778536279897907506759858725455577567606894220416678⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1436_1600 : bothSeg evalE (oGrid.idx 1436) (oGrid.dm 1436) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1436) oGrid.kl oGrid.kr 400 1600 ⟨false,
  234681083697957026137370778536279897907506759858725455577567606894220416678⟩ ⟨false, 0⟩ ⟨false,
  376888893730273099455984026381238933359743697063809226260821171650099270488⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1436_2000 : bothSeg evalE (oGrid.idx 1436) (oGrid.dm 1436) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1436) oGrid.kl oGrid.kr 400 2000 ⟨false,
  376888893730273099455984026381238933359743697063809226260821171650099270488⟩ ⟨false, 0⟩ ⟨false,
  570198725382979024744151712620372184948874695185787464814931745229993438664⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1436_2400 : bothLoop evalE (oGrid.idx 1436) (oGrid.dm 1436) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1436) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  570198725382979024744151712620372184948874695185787464814931745229993438664⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1436 : oGrid.row evalE 1436 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1436_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1436_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1436_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1436_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1436_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1436_2000).1
    (bothLoop_sound b_1436_2400).1))))))

theorem n_row_1436 : nGrid.row evalE 1436 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1436_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1436_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1436_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1436_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1436_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1436_2000).2 (bothLoop_sound b_1436_2400).2))))))

theorem b_1437_0 : bothSeg evalE (oGrid.idx 1437) (oGrid.dm 1437) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1437) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  31113055142460968915648425606303018188403544551134511669017726574449747766⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1437_400 : bothSeg evalE (oGrid.idx 1437) (oGrid.dm 1437) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1437) oGrid.kl oGrid.kr 400 400 ⟨false,
  31113055142460968915648425606303018188403544551134511669017726574449747766⟩ ⟨false, 0⟩ ⟨false,
  85914033428038571685310655076858009407659592171504300293583700567284243058⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1437_800 : bothSeg evalE (oGrid.idx 1437) (oGrid.dm 1437) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1437) oGrid.kl oGrid.kr 400 800 ⟨false,
  85914033428038571685310655076858009407659592171504300293583700567284243058⟩ ⟨false, 0⟩ ⟨false,
  146705288311783047343191535254694778053343296284185931227170702509194919854⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1437_1200 : bothSeg evalE (oGrid.idx 1437) (oGrid.dm 1437) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1437) oGrid.kl oGrid.kr 400 1200 ⟨false,
  146705288311783047343191535254694778053343296284185931227170702509194919854⟩ ⟨false, 0⟩ ⟨false,
  235833767428799675066174956060492654397061229194472114564744459462329737932⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1437_1600 : bothSeg evalE (oGrid.idx 1437) (oGrid.dm 1437) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1437) oGrid.kl oGrid.kr 400 1600 ⟨false,
  235833767428799675066174956060492654397061229194472114564744459462329737932⟩ ⟨false, 0⟩ ⟨false,
  378308777391399049598109115552791904745043360230612408801159152179117408778⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1437_2000 : bothSeg evalE (oGrid.idx 1437) (oGrid.dm 1437) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1437) oGrid.kl oGrid.kr 400 2000 ⟨false,
  378308777391399049598109115552791904745043360230612408801159152179117408778⟩ ⟨false, 0⟩ ⟨false,
  571854002492718317539424772529227515318544990208883447173551419172538668134⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1437_2400 : bothLoop evalE (oGrid.idx 1437) (oGrid.dm 1437) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1437) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  571854002492718317539424772529227515318544990208883447173551419172538668134⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1437 : oGrid.row evalE 1437 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1437_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1437_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1437_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1437_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1437_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1437_2000).1
    (bothLoop_sound b_1437_2400).1))))))

theorem n_row_1437 : nGrid.row evalE 1437 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1437_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1437_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1437_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1437_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1437_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1437_2000).2 (bothLoop_sound b_1437_2400).2))))))

theorem b_1438_0 : bothSeg evalE (oGrid.idx 1438) (oGrid.dm 1438) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1438) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  31542873498862219647877298900394263063974103960728826453304646091553801440⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1438_400 : bothSeg evalE (oGrid.idx 1438) (oGrid.dm 1438) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1438) oGrid.kl oGrid.kr 400 400 ⟨false,
  31542873498862219647877298900394263063974103960728826453304646091553801440⟩ ⟨false, 0⟩ ⟨false,
  86804442022623215360569952985164713440058751813808999192950026375306589424⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1438_800 : bothSeg evalE (oGrid.idx 1438) (oGrid.dm 1438) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1438) oGrid.kl oGrid.kr 400 800 ⟨false,
  86804442022623215360569952985164713440058751813808999192950026375306589424⟩ ⟨false, 0⟩ ⟨false,
  147549045737563873032581725891871631471026126919807214495680569857431851794⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1438_1200 : bothSeg evalE (oGrid.idx 1438) (oGrid.dm 1438) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1438) oGrid.kl oGrid.kr 400 1200 ⟨false,
  147549045737563873032581725891871631471026126919807214495680569857431851794⟩ ⟨false, 0⟩ ⟨false,
  236985373074200374570733689153145760070595984045558710811494857833633597150⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1438_1600 : bothSeg evalE (oGrid.idx 1438) (oGrid.dm 1438) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1438) oGrid.kl oGrid.kr 400 1600 ⟨false,
  236985373074200374570733689153145760070595984045558710811494857833633597150⟩ ⟨false, 0⟩ ⟨false,
  379727600018150717583987255694187053097137567359833316394044852547452407680⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1438_2000 : bothSeg evalE (oGrid.idx 1438) (oGrid.dm 1438) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1438) oGrid.kl oGrid.kr 400 2000 ⟨false,
  379727600018150717583987255694187053097137567359833316394044852547452407680⟩ ⟨false, 0⟩ ⟨false,
  573508254040917394934230106111739712197676716165413110536499967479000467360⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1438_2400 : bothLoop evalE (oGrid.idx 1438) (oGrid.dm 1438) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1438) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  573508254040917394934230106111739712197676716165413110536499967479000467360⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1438 : oGrid.row evalE 1438 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1438_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1438_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1438_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1438_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1438_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1438_2000).1
    (bothLoop_sound b_1438_2400).1))))))

theorem n_row_1438 : nGrid.row evalE 1438 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1438_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1438_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1438_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1438_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1438_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1438_2000).2 (bothLoop_sound b_1438_2400).2))))))

theorem b_1439_0 : bothSeg evalE (oGrid.idx 1439) (oGrid.dm 1439) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1439) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  31973452265738210183016916808668312910953531542188044877990777829316577856⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1439_400 : bothSeg evalE (oGrid.idx 1439) (oGrid.dm 1439) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1439) oGrid.kl oGrid.kr 400 400 ⟨false,
  31973452265738210183016916808668312910953531542188044877990777829316577856⟩ ⟨false, 0⟩ ⟨false,
  87693501302986403189140943340462223415666437052465255001687215002865295442⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1439_800 : bothSeg evalE (oGrid.idx 1439) (oGrid.dm 1439) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1439) oGrid.kl oGrid.kr 400 800 ⟨false,
  87693501302986403189140943340462223415666437052465255001687215002865295442⟩ ⟨false, 0⟩ ⟨false,
  148391728058475591791620395956903431258507667316237702921942613732790211334⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1439_1200 : bothSeg evalE (oGrid.idx 1439) (oGrid.dm 1439) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1439) oGrid.kl oGrid.kr 400 1200 ⟨false,
  148391728058475591791620395956903431258507667316237702921942613732790211334⟩ ⟨false, 0⟩ ⟨false,
  238135888395063889647585768376341677355839936437132798244960045547326339240⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1439_1600 : bothSeg evalE (oGrid.idx 1439) (oGrid.dm 1439) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1439) oGrid.kl oGrid.kr 400 1600 ⟨false,
  238135888395063889647585768376341677355839936437132798244960045547326339240⟩ ⟨false, 0⟩ ⟨false,
  381145349306432925716709771361708881133440878791619770475083459569522653908⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1439_2000 : bothSeg evalE (oGrid.idx 1439) (oGrid.dm 1439) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1439) oGrid.kl oGrid.kr 400 2000 ⟨false,
  381145349306432925716709771361708881133440878791619770475083459569522653908⟩ ⟨false, 0⟩ ⟨false,
  575161467658190964492308056617681905155252786827983767339091734133846981338⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1439_2400 : bothLoop evalE (oGrid.idx 1439) (oGrid.dm 1439) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1439) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  575161467658190964492308056617681905155252786827983767339091734133846981338⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1439 : oGrid.row evalE 1439 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1439_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1439_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1439_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1439_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1439_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1439_2000).1
    (bothLoop_sound b_1439_2400).1))))))

theorem n_row_1439 : nGrid.row evalE 1439 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1439_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1439_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1439_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1439_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1439_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1439_2000).2 (bothLoop_sound b_1439_2400).2))))))

end SandierSerfaty.CertData.Box
