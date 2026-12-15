/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1380–1391

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1380_0 : bothSeg evalE (oGrid.idx 1380) (oGrid.dm 1380) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1380) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  7526378322630886116135474320447581928243579219861478434349156296936626992⟩ ⟨false, 0⟩ = true := by
  decide +kernel

theorem b_1380_400 : bothSeg evalE (oGrid.idx 1380) (oGrid.dm 1380) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1380) oGrid.kl oGrid.kr 400 400 ⟨false,
  7526378322630886116135474320447581928243579219861478434349156296936626992⟩ ⟨false, 0⟩ ⟨false,
  36792356044329459049249042348195493389214390892887433208246458968262522762⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1380_800 : bothSeg evalE (oGrid.idx 1380) (oGrid.dm 1380) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1380) oGrid.kl oGrid.kr 400 800 ⟨false,
  36792356044329459049249042348195493389214390892887433208246458968262522762⟩ ⟨false, 0⟩ ⟨false,
  97333477023414344046181888600688214548738980613227264640660953021085637398⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1380_1200 : bothSeg evalE (oGrid.idx 1380) (oGrid.dm 1380) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1380) oGrid.kl oGrid.kr 400 1200 ⟨false,
  97333477023414344046181888600688214548738980613227264640660953021085637398⟩ ⟨false, 0⟩ ⟨false,
  169033587036063838753916319455402019673044643154135038522983185103206655102⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1380_1600 : bothSeg evalE (oGrid.idx 1380) (oGrid.dm 1380) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1380) oGrid.kl oGrid.kr 400 1600 ⟨false,
  169033587036063838753916319455402019673044643154135038522983185103206655102⟩ ⟨false, 0⟩ ⟨false,
  296307475314054996394831707842872610688338747844762764576457041902621268926⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1380_2000 : bothSeg evalE (oGrid.idx 1380) (oGrid.dm 1380) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1380) oGrid.kl oGrid.kr 400 2000 ⟨false,
  296307475314054996394831707842872610688338747844762764576457041902621268926⟩ ⟨false, 0⟩ ⟨false,
  476493941838077368792684274147362664375608936061076531731284841562456927764⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1380_2400 : bothLoop evalE (oGrid.idx 1380) (oGrid.dm 1380) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1380) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  476493941838077368792684274147362664375608936061076531731284841562456927764⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1380 : oGrid.row evalE 1380 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1380_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1380_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1380_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1380_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1380_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1380_2000).1
    (bothLoop_sound b_1380_2400).1))))))

theorem n_row_1380 : nGrid.row evalE 1380 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1380_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1380_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1380_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1380_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1380_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1380_2000).2 (bothLoop_sound b_1380_2400).2))))))

theorem b_1381_0 : bothSeg evalE (oGrid.idx 1381) (oGrid.dm 1381) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1381) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  7928988380454686577691949892749748145289379162279482184750802832155398984⟩ ⟨false, 0⟩ = true := by
  decide +kernel

theorem b_1381_400 : bothSeg evalE (oGrid.idx 1381) (oGrid.dm 1381) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1381) oGrid.kl oGrid.kr 400 400 ⟨false,
  7928988380454686577691949892749748145289379162279482184750802832155398984⟩ ⟨false, 0⟩ ⟨false,
  37599550708886399267411396194509630883187358947433184965337911181380950126⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1381_800 : bothSeg evalE (oGrid.idx 1381) (oGrid.dm 1381) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1381) oGrid.kl oGrid.kr 400 800 ⟨false,
  37599550708886399267411396194509630883187358947433184965337911181380950126⟩ ⟨false, 0⟩ ⟨false,
  98223458453608701592700851623174893746340807815175754422964867461961884028⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1381_1200 : bothSeg evalE (oGrid.idx 1381) (oGrid.dm 1381) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1381) oGrid.kl oGrid.kr 400 1200 ⟨false,
  98223458453608701592700851623174893746340807815175754422964867461961884028⟩ ⟨false, 0⟩ ⟨false,
  170220127464539733297075613939145757581990986258741745686814412280683701948⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1381_1600 : bothSeg evalE (oGrid.idx 1381) (oGrid.dm 1381) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1381) oGrid.kl oGrid.kr 400 1600 ⟨false,
  170220127464539733297075613939145757581990986258741745686814412280683701948⟩ ⟨false, 0⟩ ⟨false,
  297760153314588132915020081787617443211013776593765396479067470800822362024⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1381_2000 : bothSeg evalE (oGrid.idx 1381) (oGrid.dm 1381) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1381) oGrid.kl oGrid.kr 400 2000 ⟨false,
  297760153314588132915020081787617443211013776593765396479067470800822362024⟩ ⟨false, 0⟩ ⟨false,
  478179919971021831429511790844317446005625298781816510547174098280388204242⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1381_2400 : bothLoop evalE (oGrid.idx 1381) (oGrid.dm 1381) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1381) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  478179919971021831429511790844317446005625298781816510547174098280388204242⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1381 : oGrid.row evalE 1381 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1381_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1381_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1381_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1381_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1381_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1381_2000).1
    (bothLoop_sound b_1381_2400).1))))))

theorem n_row_1381 : nGrid.row evalE 1381 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1381_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1381_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1381_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1381_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1381_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1381_2000).2 (bothLoop_sound b_1381_2400).2))))))

theorem b_1382_0 : bothSeg evalE (oGrid.idx 1382) (oGrid.dm 1382) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1382) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  8331584798413506685202805246434244192204567899053618096522796380886309210⟩ ⟨false, 0⟩ = true := by
  decide +kernel

theorem b_1382_400 : bothSeg evalE (oGrid.idx 1382) (oGrid.dm 1382) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1382) oGrid.kl oGrid.kr 400 400 ⟨false,
  8331584798413506685202805246434244192204567899053618096522796380886309210⟩ ⟨false, 0⟩ ⟨false,
  38408299063109139569464687460743917832185285008153091817816202503652137560⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1382_800 : bothSeg evalE (oGrid.idx 1382) (oGrid.dm 1382) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1382) oGrid.kl oGrid.kr 400 800 ⟨false,
  38408299063109139569464687460743917832185285008153091817816202503652137560⟩ ⟨false, 0⟩ ⟨false,
  99111698832944047780166646130049215965924775771305856263462577579013010758⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1382_1200 : bothSeg evalE (oGrid.idx 1382) (oGrid.dm 1382) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1382) oGrid.kl oGrid.kr 400 1200 ⟨false,
  99111698832944047780166646130049215965924775771305856263462577579013010758⟩ ⟨false, 0⟩ ⟨false,
  171405965989631154236250042040222572446906693978230497334316315833832287818⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1382_1600 : bothSeg evalE (oGrid.idx 1382) (oGrid.dm 1382) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1382) oGrid.kl oGrid.kr 400 1600 ⟨false,
  171405965989631154236250042040222572446906693978230497334316315833832287818⟩ ⟨false, 0⟩ ⟨false,
  299212150298610784183468878939301839338338685928647494404592095058031444916⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1382_2000 : bothSeg evalE (oGrid.idx 1382) (oGrid.dm 1382) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1382) oGrid.kl oGrid.kr 400 2000 ⟨false,
  299212150298610784183468878939301839338338685928647494404592095058031444916⟩ ⟨false, 0⟩ ⟨false,
  479865256353384662320421082617842710448522296032788829000115280894903626302⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1382_2400 : bothLoop evalE (oGrid.idx 1382) (oGrid.dm 1382) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1382) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  479865256353384662320421082617842710448522296032788829000115280894903626302⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1382 : oGrid.row evalE 1382 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1382_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1382_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1382_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1382_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1382_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1382_2000).1
    (bothLoop_sound b_1382_2400).1))))))

theorem n_row_1382 : nGrid.row evalE 1382 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1382_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1382_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1382_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1382_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1382_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1382_2000).2 (bothLoop_sound b_1382_2400).2))))))

theorem b_1383_0 : bothSeg evalE (oGrid.idx 1383) (oGrid.dm 1383) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1383) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  8734215076519165670587933517365137191152561616901594457479074256670283750⟩ ⟨false, 0⟩ = true := by
  decide +kernel

theorem b_1383_400 : bothSeg evalE (oGrid.idx 1383) (oGrid.dm 1383) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1383) oGrid.kl oGrid.kr 400 400 ⟨false,
  8734215076519165670587933517365137191152561616901594457479074256670283750⟩ ⟨false, 0⟩ ⟨false,
  39218684583391333314705550382007026220343286933746699267510146253862173906⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1383_800 : bothSeg evalE (oGrid.idx 1383) (oGrid.dm 1383) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1383) oGrid.kl oGrid.kr 400 800 ⟨false,
  39218684583391333314705550382007026220343286933746699267510146253862173906⟩ ⟨false, 0⟩ ⟨false,
  99998257161542783704306925410021108769367677789863497073256420574041681866⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1383_1200 : bothSeg evalE (oGrid.idx 1383) (oGrid.dm 1383) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1383) oGrid.kl oGrid.kr 400 1200 ⟨false,
  99998257161542783704306925410021108769367677789863497073256420574041681866⟩ ⟨false, 0⟩ ⟨false,
  172591090091974866522110030848927599372666112252361732757846425138855482652⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1383_1600 : bothSeg evalE (oGrid.idx 1383) (oGrid.dm 1383) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1383) oGrid.kl oGrid.kr 400 1600 ⟨false,
  172591090091974866522110030848927599372666112252361732757846425138855482652⟩ ⟨false, 0⟩ ⟨false,
  300663453674790162430190550545516960588565792922795149602422043762209273346⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1383_2000 : bothSeg evalE (oGrid.idx 1383) (oGrid.dm 1383) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1383) oGrid.kl oGrid.kr 400 2000 ⟨false,
  300663453674790162430190550545516960588565792922795149602422043762209273346⟩ ⟨false, 0⟩ ⟨false,
  481549938323700412619761906190211001319728220626644445604470343111315783420⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1383_2400 : bothLoop evalE (oGrid.idx 1383) (oGrid.dm 1383) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1383) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  481549938323700412619761906190211001319728220626644445604470343111315783420⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1383 : oGrid.row evalE 1383 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1383_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1383_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1383_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1383_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1383_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1383_2000).1
    (bothLoop_sound b_1383_2400).1))))))

theorem n_row_1383 : nGrid.row evalE 1383 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1383_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1383_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1383_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1383_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1383_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1383_2000).2 (bothLoop_sound b_1383_2400).2))))))

theorem b_1384_0 : bothSeg evalE (oGrid.idx 1384) (oGrid.dm 1384) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1384) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  9136926671658704249674096454074340023839869557143105339187511745029332822⟩ ⟨false, 0⟩ = true := by
  decide +kernel

theorem b_1384_400 : bothSeg evalE (oGrid.idx 1384) (oGrid.dm 1384) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1384) oGrid.kl oGrid.kr 400 400 ⟨false,
  9136926671658704249674096454074340023839869557143105339187511745029332822⟩ ⟨false, 0⟩ ⟨false,
  40030791613768069932881724928946270476822389496050157554238714016626326518⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1384_800 : bothSeg evalE (oGrid.idx 1384) (oGrid.dm 1384) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1384) oGrid.kl oGrid.kr 400 800 ⟨false,
  40030791613768069932881724928946270476822389496050157554238714016626326518⟩ ⟨false, 0⟩ ⟨false,
  100883290873252893853616020143155752405270469753912585286696611022849208652⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1384_1200 : bothSeg evalE (oGrid.idx 1384) (oGrid.dm 1384) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1384) oGrid.kl oGrid.kr 400 1200 ⟨false,
  100883290873252893853616020143155752405270469753912585286696611022849208652⟩ ⟨false, 0⟩ ⟨false,
  173775586785618944069446730303631711025738695378244534423583273498659713774⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1384_1600 : bothSeg evalE (oGrid.idx 1384) (oGrid.dm 1384) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1384) oGrid.kl oGrid.kr 400 1600 ⟨false,
  173775586785618944069446730303631711025738695378244534423583273498659713774⟩ ⟨false, 0⟩ ⟨false,
  302114150385334613275412489549944674142986581887595325542181224516048147720⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1384_2000 : bothSeg evalE (oGrid.idx 1384) (oGrid.dm 1384) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1384) oGrid.kl oGrid.kr 400 2000 ⟨false,
  302114150385334613275412489549944674142986581887595325542181224516048147720⟩ ⟨false, 0⟩ ⟨false,
  483234052754133425633750450018199382845907897906149732424078253975789598344⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1384_2400 : bothLoop evalE (oGrid.idx 1384) (oGrid.dm 1384) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1384) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  483234052754133425633750450018199382845907897906149732424078253975789598344⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1384 : oGrid.row evalE 1384 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1384_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1384_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1384_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1384_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1384_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1384_2000).1
    (bothLoop_sound b_1384_2400).1))))))

theorem n_row_1384 : nGrid.row evalE 1384 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1384_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1384_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1384_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1384_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1384_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1384_2000).2 (bothLoop_sound b_1384_2400).2))))))

theorem b_1385_0 : bothSeg evalE (oGrid.idx 1385) (oGrid.dm 1385) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1385) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  9539755990462226625389423966020665209972343843960433277423224234376064362⟩ ⟨false, 0⟩ = true := by
  decide +kernel

theorem b_1385_400 : bothSeg evalE (oGrid.idx 1385) (oGrid.dm 1385) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1385) oGrid.kl oGrid.kr 400 400 ⟨false,
  9539755990462226625389423966020665209972343843960433277423224234376064362⟩ ⟨false, 0⟩ ⟨false,
  40844693400830132123173104677218874198140809257781702360822521337417000936⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1385_800 : bothSeg evalE (oGrid.idx 1385) (oGrid.dm 1385) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1385) oGrid.kl oGrid.kr 400 800 ⟨false,
  40844693400830132123173104677218874198140809257781702360822521337417000936⟩ ⟨false, 0⟩ ⟨false,
  101766860529031762694052402493840791028762027906788332031045636641916562736⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1385_1200 : bothSeg evalE (oGrid.idx 1385) (oGrid.dm 1385) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1385) oGrid.kl oGrid.kr 400 1200 ⟨false,
  101766860529031762694052402493840791028762027906788332031045636641916562736⟩ ⟨false, 0⟩ ⟨false,
  174959445594990378459468980969153542665049746196898496142457757526195996170⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1385_1600 : bothSeg evalE (oGrid.idx 1385) (oGrid.dm 1385) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1385) oGrid.kl oGrid.kr 400 1600 ⟨false,
  174959445594990378459468980969153542665049746196898496142457757526195996170⟩ ⟨false, 0⟩ ⟨false,
  303564229882961025030337500591509636974374689882237483232292846478115097010⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1385_2000 : bothSeg evalE (oGrid.idx 1385) (oGrid.dm 1385) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1385) oGrid.kl oGrid.kr 400 2000 ⟨false,
  303564229882961025030337500591509636974374689882237483232292846478115097010⟩ ⟨false, 0⟩ ⟨false,
  484917589027445166993387337394741566937903313184390234426675435431483348654⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1385_2400 : bothLoop evalE (oGrid.idx 1385) (oGrid.dm 1385) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1385) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  484917589027445166993387337394741566937903313184390234426675435431483348654⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1385 : oGrid.row evalE 1385 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1385_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1385_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1385_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1385_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1385_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1385_2000).1
    (bothLoop_sound b_1385_2400).1))))))

theorem n_row_1385 : nGrid.row evalE 1385 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1385_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1385_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1385_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1385_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1385_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1385_2000).2 (bothLoop_sound b_1385_2400).2))))))

theorem b_1386_0 : bothSeg evalE (oGrid.idx 1386) (oGrid.dm 1386) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1386) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  9942751711530181272803416077158776272361735455447336710696479558684180154⟩ ⟨false, 0⟩ = true := by
  decide +kernel

theorem b_1386_400 : bothSeg evalE (oGrid.idx 1386) (oGrid.dm 1386) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1386) oGrid.kl oGrid.kr 400 400 ⟨false,
  9942751711530181272803416077158776272361735455447336710696479558684180154⟩ ⟨false, 0⟩ ⟨false,
  41660464037449742451111151085296530312067170479795787223249047807482507612⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1386_800 : bothSeg evalE (oGrid.idx 1386) (oGrid.dm 1386) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1386) oGrid.kl oGrid.kr 400 800 ⟨false,
  41660464037449742451111151085296530312067170479795787223249047807482507612⟩ ⟨false, 0⟩ ⟨false,
  102649081473209087417900618465272083078086774459288572268096075807546839152⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1386_1200 : bothSeg evalE (oGrid.idx 1386) (oGrid.dm 1386) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1386) oGrid.kl oGrid.kr 400 1200 ⟨false,
  102649081473209087417900618465272083078086774459288572268096075807546839152⟩ ⟨false, 0⟩ ⟨false,
  176142716991598187949012453568076751138749235927239764611145748994534359838⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1386_1600 : bothSeg evalE (oGrid.idx 1386) (oGrid.dm 1386) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1386) oGrid.kl oGrid.kr 400 1600 ⟨false,
  176142716991598187949012453568076751138749235927239764611145748994534359838⟩ ⟨false, 0⟩ ⟨false,
  305013742567597738540288968219038853093085415200217618719720545724934957772⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1386_2000 : bothSeg evalE (oGrid.idx 1386) (oGrid.dm 1386) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1386) oGrid.kl oGrid.kr 400 2000 ⟨false,
  305013742567597738540288968219038853093085415200217618719720545724934957772⟩ ⟨false, 0⟩ ⟨false,
  486600597473697055347284344905456124337301558141303475508921748642284600592⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1386_2400 : bothLoop evalE (oGrid.idx 1386) (oGrid.dm 1386) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1386) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  486600597473697055347284344905456124337301558141303475508921748642284600592⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1386 : oGrid.row evalE 1386 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1386_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1386_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1386_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1386_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1386_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1386_2000).1
    (bothLoop_sound b_1386_2400).1))))))

theorem n_row_1386 : nGrid.row evalE 1386 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1386_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1386_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1386_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1386_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1386_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1386_2000).2 (bothLoop_sound b_1386_2400).2))))))

theorem b_1387_0 : bothSeg evalE (oGrid.idx 1387) (oGrid.dm 1387) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1387) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  10345945951087065382760328933094876059973067881045301152647072089530786822⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1387_400 : bothSeg evalE (oGrid.idx 1387) (oGrid.dm 1387) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1387) oGrid.kl oGrid.kr 400 400 ⟨false,
  10345945951087065382760328933094876059973067881045301152647072089530786822⟩ ⟨false, 0⟩ ⟨false,
  42478176890664714210216472655076798052040611675168923040742883514507960558⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1387_800 : bothSeg evalE (oGrid.idx 1387) (oGrid.dm 1387) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1387) oGrid.kl oGrid.kr 400 800 ⟨false,
  42478176890664714210216472655076798052040611675168923040742883514507960558⟩ ⟨false, 0⟩ ⟨false,
  103530054994722800481738405504956416332473382076532624552145562982704422202⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1387_1200 : bothSeg evalE (oGrid.idx 1387) (oGrid.dm 1387) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1387) oGrid.kl oGrid.kr 400 1200 ⟨false,
  103530054994722800481738405504956416332473382076532624552145562982704422202⟩ ⟨false, 0⟩ ⟨false,
  177325441039208657919410072439733480141916163484955636031816600489657562824⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1387_1600 : bothSeg evalE (oGrid.idx 1387) (oGrid.dm 1387) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1387) oGrid.kl oGrid.kr 400 1600 ⟨false,
  177325441039208657919410072439733480141916163484955636031816600489657562824⟩ ⟨false, 0⟩ ⟨false,
  306462728431559588702985215648255673639381801322985183919948294921095145544⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1387_2000 : bothSeg evalE (oGrid.idx 1387) (oGrid.dm 1387) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1387) oGrid.kl oGrid.kr 400 2000 ⟨false,
  306462728431559588702985215648255673639381801322985183919948294921095145544⟩ ⟨false, 0⟩ ⟨false,
  488283118015425424707527096610753285771961533177411761326293829336499799868⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1387_2400 : bothLoop evalE (oGrid.idx 1387) (oGrid.dm 1387) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1387) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  488283118015425424707527096610753285771961533177411761326293829336499799868⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1387 : oGrid.row evalE 1387 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1387_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1387_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1387_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1387_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1387_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1387_2000).1
    (bothLoop_sound b_1387_2400).1))))))

theorem n_row_1387 : nGrid.row evalE 1387 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1387_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1387_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1387_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1387_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1387_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1387_2000).2 (bothLoop_sound b_1387_2400).2))))))

theorem b_1388_0 : bothSeg evalE (oGrid.idx 1388) (oGrid.dm 1388) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1388) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  10749380989308906873745831210690348764946546023491026177057548508128062882⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1388_400 : bothSeg evalE (oGrid.idx 1388) (oGrid.dm 1388) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1388) oGrid.kl oGrid.kr 400 400 ⟨false,
  10749380989308906873745831210690348764946546023491026177057548508128062882⟩ ⟨false, 0⟩ ⟨false,
  43297901267069959556082951152754812096964160187671990478478115305255603610⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1388_800 : bothSeg evalE (oGrid.idx 1388) (oGrid.dm 1388) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1388) oGrid.kl oGrid.kr 400 800 ⟨false,
  43297901267069959556082951152754812096964160187671990478478115305255603610⟩ ⟨false, 0⟩ ⟨false,
  104409838915958425297243935695487495339900544070754773314992663209947421498⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1388_1200 : bothSeg evalE (oGrid.idx 1388) (oGrid.dm 1388) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1388) oGrid.kl oGrid.kr 400 1200 ⟨false,
  104409838915958425297243935695487495339900544070754773314992663209947421498⟩ ⟨false, 0⟩ ⟨false,
  178507613006095450168238513823769657179761973748718182513848227583123553518⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1388_1600 : bothSeg evalE (oGrid.idx 1388) (oGrid.dm 1388) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1388) oGrid.kl oGrid.kr 400 1600 ⟨false,
  178507613006095450168238513823769657179761973748718182513848227583123553518⟩ ⟨false, 0⟩ ⟨false,
  307911182671797815065151841429600583964964196756146825246393964662995882646⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1388_2000 : bothSeg evalE (oGrid.idx 1388) (oGrid.dm 1388) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1388) oGrid.kl oGrid.kr 400 2000 ⟨false,
  307911182671797815065151841429600583964964196756146825246393964662995882646⟩ ⟨false, 0⟩ ⟨false,
  489965145779891355852163956266780872107872506445677889354373239944432456638⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1388_2400 : bothLoop evalE (oGrid.idx 1388) (oGrid.dm 1388) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1388) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  489965145779891355852163956266780872107872506445677889354373239944432456638⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1388 : oGrid.row evalE 1388 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1388_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1388_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1388_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1388_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1388_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1388_2000).1
    (bothLoop_sound b_1388_2400).1))))))

theorem n_row_1388 : nGrid.row evalE 1388 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1388_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1388_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1388_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1388_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1388_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1388_2000).2 (bothLoop_sound b_1388_2400).2))))))

theorem b_1389_0 : bothSeg evalE (oGrid.idx 1389) (oGrid.dm 1389) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1389) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  11153087727233298161419459557068705723418241325276135533087378538830724990⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1389_400 : bothSeg evalE (oGrid.idx 1389) (oGrid.dm 1389) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1389) oGrid.kl oGrid.kr 400 400 ⟨false,
  11153087727233298161419459557068705723418241325276135533087378538830724990⟩ ⟨false, 0⟩ ⟨false,
  44119695166523120456340015192311346250080058238076239706650032787562529402⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1389_800 : bothSeg evalE (oGrid.idx 1389) (oGrid.dm 1389) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1389) oGrid.kl oGrid.kr 400 800 ⟨false,
  44119695166523120456340015192311346250080058238076239706650032787562529402⟩ ⟨false, 0⟩ ⟨false,
  105288559492321050821940424435739555325518885149015363766194920758621730424⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1389_1200 : bothSeg evalE (oGrid.idx 1389) (oGrid.dm 1389) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1389) oGrid.kl oGrid.kr 400 1200 ⟨false,
  105288559492321050821940424435739555325518885149015363766194920758621730424⟩ ⟨false, 0⟩ ⟨false,
  179689301682919071911994083592787165997035516195720973081884794765745289680⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1389_1600 : bothSeg evalE (oGrid.idx 1389) (oGrid.dm 1389) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1389) oGrid.kl oGrid.kr 400 1600 ⟨false,
  179689301682919071911994083592787165997035516195720973081884794765745289680⟩ ⟨false, 0⟩ ⟨false,
  309359174007779332365517958261240494561379792924857921363850245074948988976⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1389_2000 : bothSeg evalE (oGrid.idx 1389) (oGrid.dm 1389) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1389) oGrid.kl oGrid.kr 400 2000 ⟨false,
  309359174007779332365517958261240494561379792924857921363850245074948988976⟩ ⟨false, 0⟩ ⟨false,
  491646749416959867652747146796738269852818845171457817166523606552952641364⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1389_2400 : bothLoop evalE (oGrid.idx 1389) (oGrid.dm 1389) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1389) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  491646749416959867652747146796738269852818845171457817166523606552952641364⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1389 : oGrid.row evalE 1389 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1389_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1389_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1389_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1389_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1389_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1389_2000).1
    (bothLoop_sound b_1389_2400).1))))))

theorem n_row_1389 : nGrid.row evalE 1389 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1389_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1389_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1389_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1389_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1389_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1389_2000).2 (bothLoop_sound b_1389_2400).2))))))

theorem b_1390_0 : bothSeg evalE (oGrid.idx 1390) (oGrid.dm 1390) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1390) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  11557099618841913793247340305922489400099892676695790414414466829591648926⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1390_400 : bothSeg evalE (oGrid.idx 1390) (oGrid.dm 1390) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1390) oGrid.kl oGrid.kr 400 400 ⟨false,
  11557099618841913793247340305922489400099892676695790414414466829591648926⟩ ⟨false, 0⟩ ⟨false,
  44943616240933105468768812628885301096481440929905003021567185243873676604⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1390_800 : bothSeg evalE (oGrid.idx 1390) (oGrid.dm 1390) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1390) oGrid.kl oGrid.kr 400 800 ⟨false,
  44943616240933105468768812628885301096481440929905003021567185243873676604⟩ ⟨false, 0⟩ ⟨false,
  106166237233350209031999278174844803117842045714639132773750250885585146068⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1390_1200 : bothSeg evalE (oGrid.idx 1390) (oGrid.dm 1390) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1390) oGrid.kl oGrid.kr 400 1200 ⟨false,
  106166237233350209031999278174844803117842045714639132773750250885585146068⟩ ⟨false, 0⟩ ⟨false,
  180870473351272879758505064875417506353720834733534556263741130289608198562⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1390_1600 : bothSeg evalE (oGrid.idx 1390) (oGrid.dm 1390) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1390) oGrid.kl oGrid.kr 400 1600 ⟨false,
  180870473351272879758505064875417506353720834733534556263741130289608198562⟩ ⟨false, 0⟩ ⟨false,
  310806668650032536282994673931664565695494869236425823995815247347370832522⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1390_2000 : bothSeg evalE (oGrid.idx 1390) (oGrid.dm 1390) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1390) oGrid.kl oGrid.kr 400 2000 ⟨false,
  310806668650032536282994673931664565695494869236425823995815247347370832522⟩ ⟨false, 0⟩ ⟨false,
  493327895067645643586103215134287138531625170277589144267345708951821311138⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1390_2400 : bothLoop evalE (oGrid.idx 1390) (oGrid.dm 1390) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1390) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  493327895067645643586103215134287138531625170277589144267345708951821311138⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1390 : oGrid.row evalE 1390 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1390_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1390_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1390_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1390_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1390_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1390_2000).1
    (bothLoop_sound b_1390_2400).1))))))

theorem n_row_1390 : nGrid.row evalE 1390 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1390_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1390_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1390_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1390_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1390_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1390_2000).2 (bothLoop_sound b_1390_2400).2))))))

theorem b_1391_0 : bothSeg evalE (oGrid.idx 1391) (oGrid.dm 1391) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1391) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  11961446895645326908205504034620748063465277477411064492985466331807048654⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1391_400 : bothSeg evalE (oGrid.idx 1391) (oGrid.dm 1391) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1391) oGrid.kl oGrid.kr 400 400 ⟨false,
  11961446895645326908205504034620748063465277477411064492985466331807048654⟩ ⟨false, 0⟩ ⟨false,
  45769718760651126772704520099086484738068525572349097259692136858617369178⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1391_800 : bothSeg evalE (oGrid.idx 1391) (oGrid.dm 1391) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1391) oGrid.kl oGrid.kr 400 800 ⟨false,
  45769718760651126772704520099086484738068525572349097259692136858617369178⟩ ⟨false, 0⟩ ⟨false,
  107042999159129437582773082069627739685783422385482343201373077535298568158⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1391_1200 : bothSeg evalE (oGrid.idx 1391) (oGrid.dm 1391) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1391) oGrid.kl oGrid.kr 400 1200 ⟨false,
  107042999159129437582773082069627739685783422385482343201373077535298568158⟩ ⟨false, 0⟩ ⟨false,
  182051204456764131460116961653187603796150278482049170114329196056240557948⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1391_1600 : bothSeg evalE (oGrid.idx 1391) (oGrid.dm 1391) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1391) oGrid.kl oGrid.kr 400 1600 ⟨false,
  182051204456764131460116961653187603796150278482049170114329196056240557948⟩ ⟨false, 0⟩ ⟨false,
  312253742973228157201062126722465733066273513359194747501684368538957417870⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1391_2000 : bothSeg evalE (oGrid.idx 1391) (oGrid.dm 1391) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1391) oGrid.kl oGrid.kr 400 2000 ⟨false,
  312253742973228157201062126722465733066273513359194747501684368538957417870⟩ ⟨false, 0⟩ ⟨false,
  495008659037193806241736609191162395365353329608245136171164162235246909648⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1391_2400 : bothLoop evalE (oGrid.idx 1391) (oGrid.dm 1391) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1391) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  495008659037193806241736609191162395365353329608245136171164162235246909648⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1391 : oGrid.row evalE 1391 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1391_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1391_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1391_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1391_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1391_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1391_2000).1
    (bothLoop_sound b_1391_2400).1))))))

theorem n_row_1391 : nGrid.row evalE 1391 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1391_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1391_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1391_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1391_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1391_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1391_2000).2 (bothLoop_sound b_1391_2400).2))))))

end SandierSerfaty.CertData.Box
