/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateTable.Coverage18

/-! # Coverage certificate for the topology profiles -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch385 : Certificate 149 1467 991 :=
  .split ⟨51, of_decide_eq_true rfl⟩ certificateBranch386
    certificateBranch387

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch385Checked : Certificate.checkMask projection candidates clauses
    100353380642886317008575102520632054948824064
    32
    certificateBranch385 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100353380642886317008575102520632054948824064
    32
    100353380642886317008575102522883854762509312
    2251799813685280
    ⟨51, of_decide_eq_true rfl⟩ certificateBranch386 certificateBranch387
    (by decide +kernel) certificateBranch386Checked certificateBranch387Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch383 : Certificate 149 1467 991 :=
  .split ⟨146, of_decide_eq_true rfl⟩ certificateBranch384
    certificateBranch385

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch383Checked : Certificate.checkMask projection candidates clauses
    11150399848763824442432229430038608924902400
    32
    certificateBranch383 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    11150399848763824442432229430038608924902400
    32
    100353380642886317008575102520632054948824064
    89202980794122492566142873090593446023921696
    ⟨146, of_decide_eq_true rfl⟩ certificateBranch384 certificateBranch385
    (by decide +kernel) certificateBranch384Checked certificateBranch385Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch381 : Certificate 149 1467 991 :=
  .split ⟨143, of_decide_eq_true rfl⟩ certificateBranch382
    certificateBranch383

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch381Checked : Certificate.checkMask projection candidates clauses
    27249498512871664370293714428171912192
    32
    certificateBranch381 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    27249498512871664370293714428171912192
    32
    11150399848763824442432229430038608924902400
    11150372599265311570767859136324180752990240
    ⟨143, of_decide_eq_true rfl⟩ certificateBranch382 certificateBranch383
    (by decide +kernel) certificateBranch382Checked certificateBranch383Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch379 : Certificate 149 1467 991 :=
  .split ⟨122, of_decide_eq_true rfl⟩ certificateBranch380
    certificateBranch381

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch379Checked : Certificate.checkMask projection candidates clauses
    21932586529732000878678486187050533888
    32
    certificateBranch379 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    21932586529732000878678486187050533888
    32
    27249498512871664370293714428171912192
    5316911983139663491615228241121378336
    ⟨122, of_decide_eq_true rfl⟩ certificateBranch380 certificateBranch381
    (by decide +kernel) certificateBranch380Checked certificateBranch381Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch377 : Certificate 149 1467 991 :=
  .split ⟨124, of_decide_eq_true rfl⟩ certificateBranch378
    certificateBranch379

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch377Checked : Certificate.checkMask projection candidates clauses
    664938597173346912217573222565020672
    32
    certificateBranch377 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    664938597173346912217573222565020672
    32
    21932586529732000878678486187050533888
    21267647932558653966460912964485513248
    ⟨124, of_decide_eq_true rfl⟩ certificateBranch378 certificateBranch379
    (by decide +kernel) certificateBranch378Checked certificateBranch379Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch375 : Certificate 149 1467 991 :=
  .split ⟨119, of_decide_eq_true rfl⟩ certificateBranch376
    certificateBranch377

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch375Checked : Certificate.checkMask projection candidates clauses
    324599280888975765669692424848384
    32
    certificateBranch375 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    324599280888975765669692424848384
    32
    664938597173346912217573222565020672
    664613997892457936451903530140172320
    ⟨119, of_decide_eq_true rfl⟩ certificateBranch376 certificateBranch377
    (by decide +kernel) certificateBranch376Checked certificateBranch377Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch373 : Certificate 149 1467 991 :=
  .split ⟨108, of_decide_eq_true rfl⟩ certificateBranch374
    certificateBranch375

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch373Checked : Certificate.checkMask projection candidates clauses
    80727230549038886536404272128
    32
    certificateBranch373 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    80727230549038886536404272128
    32
    324599280888975765669692424848384
    324518553658426726783156020576288
    ⟨108, of_decide_eq_true rfl⟩ certificateBranch374 certificateBranch375
    (by decide +kernel) certificateBranch374Checked certificateBranch375Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch371 : Certificate 149 1467 991 :=
  .split ⟨96, of_decide_eq_true rfl⟩ certificateBranch372
    certificateBranch373

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch371Checked : Certificate.checkMask projection candidates clauses
    1499068034774548942860321792
    32
    certificateBranch371 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    1499068034774548942860321792
    32
    80727230549038886536404272128
    79228162514264337593543950368
    ⟨96, of_decide_eq_true rfl⟩ certificateBranch372 certificateBranch373
    (by decide +kernel) certificateBranch372Checked certificateBranch373Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch369 : Certificate 149 1467 991 :=
  .split ⟨87, of_decide_eq_true rfl⟩ certificateBranch370
    certificateBranch371

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch369Checked : Certificate.checkMask projection candidates clauses
    1344325529863876408497931264
    32
    certificateBranch369 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    1344325529863876408497931264
    32
    1499068034774548942860321792
    154742504910672534362390560
    ⟨87, of_decide_eq_true rfl⟩ certificateBranch370 certificateBranch371
    (by decide +kernel) certificateBranch370Checked certificateBranch371Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch367 : Certificate 149 1467 991 :=
  .split ⟨86, of_decide_eq_true rfl⟩ certificateBranch368
    certificateBranch369

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch367Checked : Certificate.checkMask projection candidates clauses
    1266954277408540141316736000
    32
    certificateBranch367 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    1266954277408540141316736000
    32
    1344325529863876408497931264
    77371252455336267181195296
    ⟨86, of_decide_eq_true rfl⟩ certificateBranch368 certificateBranch369
    (by decide +kernel) certificateBranch368Checked certificateBranch369Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch365 : Certificate 149 1467 991 :=
  .split ⟨84, of_decide_eq_true rfl⟩ certificateBranch366
    certificateBranch367

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch365Checked : Certificate.checkMask projection candidates clauses
    1247611464294706074521437184
    32
    certificateBranch365 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    1247611464294706074521437184
    32
    1266954277408540141316736000
    19342813113834066795298848
    ⟨84, of_decide_eq_true rfl⟩ certificateBranch366 certificateBranch367
    (by decide +kernel) certificateBranch366Checked certificateBranch367Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch363 : Certificate 149 1467 991 :=
  .split ⟨83, of_decide_eq_true rfl⟩ certificateBranch364
    certificateBranch365

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch363Checked : Certificate.checkMask projection candidates clauses
    1237940057737789041123787776
    32
    certificateBranch363 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    1237940057737789041123787776
    32
    1247611464294706074521437184
    9671406556917033397649440
    ⟨83, of_decide_eq_true rfl⟩ certificateBranch364 certificateBranch365
    (by decide +kernel) certificateBranch364Checked certificateBranch365Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch361 : Certificate 149 1467 991 :=
  .split ⟨64, of_decide_eq_true rfl⟩ certificateBranch362
    certificateBranch363

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch361Checked : Certificate.checkMask projection candidates clauses
    1237940039291044967414236160
    32
    certificateBranch361 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    1237940039291044967414236160
    32
    1237940057737789041123787776
    18446744073709551648
    ⟨64, of_decide_eq_true rfl⟩ certificateBranch362 certificateBranch363
    (by decide +kernel) certificateBranch362Checked certificateBranch363Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch359 : Certificate 149 1467 991 :=
  .split ⟨52, of_decide_eq_true rfl⟩ certificateBranch360
    certificateBranch361

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch359Checked : Certificate.checkMask projection candidates clauses
    1237940039286541367786865664
    32
    certificateBranch359 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    1237940039286541367786865664
    32
    1237940039291044967414236160
    4503599627370528
    ⟨52, of_decide_eq_true rfl⟩ certificateBranch360 certificateBranch361
    (by decide +kernel) certificateBranch360Checked certificateBranch361Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch357 : Certificate 149 1467 991 :=
  .split ⟨50, of_decide_eq_true rfl⟩ certificateBranch358
    certificateBranch359

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch357Checked : Certificate.checkMask projection candidates clauses
    1237940039285415467880023040
    32
    certificateBranch357 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    1237940039285415467880023040
    32
    1237940039286541367786865664
    1125899906842656
    ⟨50, of_decide_eq_true rfl⟩ certificateBranch358 certificateBranch359
    (by decide +kernel) certificateBranch358Checked certificateBranch359Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch355 : Certificate 149 1467 991 :=
  .split ⟨33, of_decide_eq_true rfl⟩ certificateBranch356
    certificateBranch357

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch355Checked : Certificate.checkMask projection candidates clauses
    1237940039285415459290088448
    32
    certificateBranch355 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    1237940039285415459290088448
    32
    1237940039285415467880023040
    8589934624
    ⟨33, of_decide_eq_true rfl⟩ certificateBranch356 certificateBranch357
    (by decide +kernel) certificateBranch356Checked certificateBranch357Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch353 : Certificate 149 1467 991 :=
  .split ⟨90, of_decide_eq_true rfl⟩ certificateBranch354
    certificateBranch355

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch353Checked : Certificate.checkMask projection candidates clauses
    35184390964224
    32
    certificateBranch353 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    35184390964224
    32
    1237940039285415459290088448
    1237940039285380274899124256
    ⟨90, of_decide_eq_true rfl⟩ certificateBranch354 certificateBranch355
    (by decide +kernel) certificateBranch354Checked certificateBranch355Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch351 : Certificate 149 1467 991 :=
  .split ⟨10, of_decide_eq_true rfl⟩ certificateBranch352
    certificateBranch353

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch351Checked : Certificate.checkMask projection candidates clauses
    35184390963200
    32
    certificateBranch351 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    35184390963200
    32
    35184390964224
    1056
    ⟨10, of_decide_eq_true rfl⟩ certificateBranch352 certificateBranch353
    (by decide +kernel) certificateBranch352Checked certificateBranch353Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch349 : Certificate 149 1467 991 :=
  .split ⟨24, of_decide_eq_true rfl⟩ certificateBranch350
    certificateBranch351

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch349Checked : Certificate.checkMask projection candidates clauses
    35184374185984
    32
    certificateBranch349 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    35184374185984
    32
    35184390963200
    16777248
    ⟨24, of_decide_eq_true rfl⟩ certificateBranch350 certificateBranch351
    (by decide +kernel) certificateBranch350Checked certificateBranch351Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch347 : Certificate 149 1467 991 :=
  .split ⟨21, of_decide_eq_true rfl⟩ certificateBranch348
    certificateBranch349

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch347Checked : Certificate.checkMask projection candidates clauses
    35184372088832
    32
    certificateBranch347 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    35184372088832
    32
    35184374185984
    2097184
    ⟨21, of_decide_eq_true rfl⟩ certificateBranch348 certificateBranch349
    (by decide +kernel) certificateBranch348Checked certificateBranch349Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch460 : Certificate 149 1467 991 :=
  (.reject ⟨19, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch460Checked : Certificate.checkMask projection candidates clauses
    35184372088864
    0
    certificateBranch460 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert319 : Certificate 149 1467 991 :=
  .split ⟨5, of_decide_eq_true rfl⟩ certificateBranch347
    certificateBranch460

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert319Checked : Certificate.checkMask projection candidates clauses
    35184372088832
    0
    cert319 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    35184372088832
    0
    35184372088864
    32
    ⟨5, of_decide_eq_true rfl⟩ certificateBranch347 certificateBranch460
    (by decide +kernel) certificateBranch347Checked certificateBranch460Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert1 : Certificate 149 1467 991 :=
  .split ⟨45, of_decide_eq_true rfl⟩ cert2
    cert319

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert1Checked : Certificate.checkMask projection candidates clauses
    0
    0
    cert1 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    0
    0
    35184372088832
    35184372088832
    ⟨45, of_decide_eq_true rfl⟩ cert2 cert319
    (by decide +kernel) cert2Checked cert319Checked

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
