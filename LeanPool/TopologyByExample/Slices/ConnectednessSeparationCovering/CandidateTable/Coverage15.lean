/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateTable.Coverage14

/-! # Coverage certificate for the topology profiles -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch326 : Certificate 149 1467 991 :=
  .split ⟨109, of_decide_eq_true rfl⟩ certificateBranch327
    certificateBranch332

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch326Checked : Certificate.checkMask projection candidates clauses
    594456794479618888311692783603366238479713280
    95704415788122417763291345661362186832
    certificateBranch326 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    594456794479618888311692783603366238479713280
    95704415788122417763291345661362186832
    594456794480267925419009637056932550520865792
    95705064825229734616744911973403339344
    ⟨109, of_decide_eq_true rfl⟩ certificateBranch327 certificateBranch332
    (by decide +kernel) certificateBranch327Checked certificateBranch332Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch333 : Certificate 149 1467 991 :=
  (.reject ⟨32, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch333Checked : Certificate.checkMask projection candidates clauses
    594456794479618888311692783603366238479713792
    95704415788122417763291345661362186320
    certificateBranch333 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch325 : Certificate 149 1467 991 :=
  .split ⟨9, of_decide_eq_true rfl⟩ certificateBranch326
    certificateBranch333

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch325Checked : Certificate.checkMask projection candidates clauses
    594456794479618888311692783603366238479713280
    95704415788122417763291345661362186320
    certificateBranch325 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    594456794479618888311692783603366238479713280
    95704415788122417763291345661362186320
    594456794479618888311692783603366238479713792
    95704415788122417763291345661362186832
    ⟨9, of_decide_eq_true rfl⟩ certificateBranch326 certificateBranch333
    (by decide +kernel) certificateBranch326Checked certificateBranch333Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch334 : Certificate 149 1467 991 :=
  (.reject ⟨695, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch334Checked : Certificate.checkMask projection candidates clauses
    594456794479618888311692783603366238479721472
    95704415788122417763291345661362178128
    certificateBranch334 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch324 : Certificate 149 1467 991 :=
  .split ⟨13, of_decide_eq_true rfl⟩ certificateBranch325
    certificateBranch334

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch324Checked : Certificate.checkMask projection candidates clauses
    594456794479618888311692783603366238479713280
    95704415788122417763291345661362178128
    certificateBranch324 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    594456794479618888311692783603366238479713280
    95704415788122417763291345661362178128
    594456794479618888311692783603366238479721472
    95704415788122417763291345661362186320
    ⟨13, of_decide_eq_true rfl⟩ certificateBranch325 certificateBranch334
    (by decide +kernel) certificateBranch325Checked certificateBranch334Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch322 : Certificate 149 1467 991 :=
  .split ⟨127, of_decide_eq_true rfl⟩ certificateBranch323
    certificateBranch324

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch322Checked : Certificate.checkMask projection candidates clauses
    594456624338435427842461051916062522595607552
    95704415788122417763291345661362178128
    certificateBranch322 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    594456624338435427842461051916062522595607552
    95704415788122417763291345661362178128
    594456794479618888311692783603366238479713280
    265845599248591649494978649377246283856
    ⟨127, of_decide_eq_true rfl⟩ certificateBranch323 certificateBranch324
    (by decide +kernel) certificateBranch323Checked certificateBranch324Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch320 : Certificate 149 1467 991 :=
  .split ⟨43, of_decide_eq_true rfl⟩ certificateBranch321
    certificateBranch322

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch320Checked : Certificate.checkMask projection candidates clauses
    594456624338435427842461051916053726502585344
    95704415788122417763291345661362178128
    certificateBranch320 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    594456624338435427842461051916053726502585344
    95704415788122417763291345661362178128
    594456624338435427842461051916062522595607552
    95704415788122417763291354457455200336
    ⟨43, of_decide_eq_true rfl⟩ certificateBranch321 certificateBranch322
    (by decide +kernel) certificateBranch321Checked certificateBranch322Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch335 : Certificate 149 1467 991 :=
  (.reject ⟨513, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch335Checked : Certificate.checkMask projection candidates clauses
    594456624338435507070623566180391320046535680
    95704415708894255249027008067818227792
    certificateBranch335 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch319 : Certificate 149 1467 991 :=
  .split ⟨96, of_decide_eq_true rfl⟩ certificateBranch320
    certificateBranch335

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch319Checked : Certificate.checkMask projection candidates clauses
    594456624338435427842461051916053726502585344
    95704415708894255249027008067818227792
    certificateBranch319 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    594456624338435427842461051916053726502585344
    95704415708894255249027008067818227792
    594456624338435507070623566180391320046535680
    95704415788122417763291345661362178128
    ⟨96, of_decide_eq_true rfl⟩ certificateBranch320 certificateBranch335
    (by decide +kernel) certificateBranch320Checked certificateBranch335Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch336 : Certificate 149 1467 991 :=
  (.reject ⟨478, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch336Checked : Certificate.checkMask projection candidates clauses
    594456624338435430318341130486814276300833792
    95704415706418375170456247518019979344
    certificateBranch336 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch318 : Certificate 149 1467 991 :=
  .split ⟨91, of_decide_eq_true rfl⟩ certificateBranch319
    certificateBranch336

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch318Checked : Certificate.checkMask projection candidates clauses
    594456624338435427842461051916053726502585344
    95704415706418375170456247518019979344
    certificateBranch318 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    594456624338435427842461051916053726502585344
    95704415706418375170456247518019979344
    594456624338435430318341130486814276300833792
    95704415708894255249027008067818227792
    ⟨91, of_decide_eq_true rfl⟩ certificateBranch319 certificateBranch336
    (by decide +kernel) certificateBranch319Checked certificateBranch336Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch316 : Certificate 149 1467 991 :=
  .split ⟨63, of_decide_eq_true rfl⟩ certificateBranch317
    certificateBranch318

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch316Checked : Certificate.checkMask projection candidates clauses
    594456624338435427842461042692681689647809536
    95704415706418375170456247518019979344
    certificateBranch316 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    594456624338435427842461042692681689647809536
    95704415706418375170456247518019979344
    594456624338435427842461051916053726502585344
    95704415706418375179679619554874755152
    ⟨63, of_decide_eq_true rfl⟩ certificateBranch317 certificateBranch318
    (by decide +kernel) certificateBranch317Checked certificateBranch318Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch337 : Certificate 149 1467 991 :=
  (.reject ⟨315, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch337Checked : Certificate.checkMask projection candidates clauses
    594456624338435427842461042764739283685737472
    95704415706418375170384189923982051408
    certificateBranch337 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch315 : Certificate 149 1467 991 :=
  .split ⟨56, of_decide_eq_true rfl⟩ certificateBranch316
    certificateBranch337

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch315Checked : Certificate.checkMask projection candidates clauses
    594456624338435427842461042692681689647809536
    95704415706418375170384189923982051408
    certificateBranch315 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    594456624338435427842461042692681689647809536
    95704415706418375170384189923982051408
    594456624338435427842461042764739283685737472
    95704415706418375170456247518019979344
    ⟨56, of_decide_eq_true rfl⟩ certificateBranch316 certificateBranch337
    (by decide +kernel) certificateBranch316Checked certificateBranch337Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch338 : Certificate 149 1467 991 :=
  (.reject ⟨27, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch338Checked : Certificate.checkMask projection candidates clauses
    594456624338435427842461042692681689647809600
    95704415706418375170384189923982051344
    certificateBranch338 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch314 : Certificate 149 1467 991 :=
  .split ⟨6, of_decide_eq_true rfl⟩ certificateBranch315
    certificateBranch338

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch314Checked : Certificate.checkMask projection candidates clauses
    594456624338435427842461042692681689647809536
    95704415706418375170384189923982051344
    certificateBranch314 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    594456624338435427842461042692681689647809536
    95704415706418375170384189923982051344
    594456624338435427842461042692681689647809600
    95704415706418375170384189923982051408
    ⟨6, of_decide_eq_true rfl⟩ certificateBranch315 certificateBranch338
    (by decide +kernel) certificateBranch315Checked certificateBranch338Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch339 : Certificate 149 1467 991 :=
  (.reject ⟨15, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch339Checked : Certificate.checkMask projection candidates clauses
    594456624338435427842461042692681689647809552
    95704415706418375170384189923982051328
    certificateBranch339 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch313 : Certificate 149 1467 991 :=
  .split ⟨4, of_decide_eq_true rfl⟩ certificateBranch314
    certificateBranch339

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch313Checked : Certificate.checkMask projection candidates clauses
    594456624338435427842461042692681689647809536
    95704415706418375170384189923982051328
    certificateBranch313 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    594456624338435427842461042692681689647809536
    95704415706418375170384189923982051328
    594456624338435427842461042692681689647809552
    95704415706418375170384189923982051344
    ⟨4, of_decide_eq_true rfl⟩ certificateBranch314 certificateBranch339
    (by decide +kernel) certificateBranch314Checked certificateBranch339Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch311 : Certificate 149 1467 991 :=
  .split ⟨129, of_decide_eq_true rfl⟩ certificateBranch312
    certificateBranch313

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch311Checked : Certificate.checkMask projection candidates clauses
    594455943773701585965534115943466826111386624
    95704415706418375170384189923982051328
    certificateBranch311 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    594455943773701585965534115943466826111386624
    95704415706418375170384189923982051328
    594456624338435427842461042692681689647809536
    776269149548295302097133404787518474240
    ⟨129, of_decide_eq_true rfl⟩ certificateBranch312 certificateBranch313
    (by decide +kernel) certificateBranch312Checked certificateBranch313Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch309 : Certificate 149 1467 991 :=
  .split ⟨141, of_decide_eq_true rfl⟩ certificateBranch310
    certificateBranch311

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch309Checked : Certificate.checkMask projection candidates clauses
    591668350623885258072842151159385780923139072
    95704415706418375170384189923982051328
    certificateBranch309 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    591668350623885258072842151159385780923139072
    95704415706418375170384189923982051328
    594455943773701585965534115943466826111386624
    2787688854232034311067135168270969170298880
    ⟨141, of_decide_eq_true rfl⟩ certificateBranch310 certificateBranch311
    (by decide +kernel) certificateBranch310Checked certificateBranch311Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch307 : Certificate 149 1467 991 :=
  .split ⟨65, of_decide_eq_true rfl⟩ certificateBranch308
    certificateBranch309

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch307Checked : Certificate.checkMask projection candidates clauses
    591668350623885258072842114265897633504035840
    95704415706418375170384189923982051328
    certificateBranch307 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    591668350623885258072842114265897633504035840
    95704415706418375170384189923982051328
    591668350623885258072842151159385780923139072
    95704415706418375207277678071401154560
    ⟨65, of_decide_eq_true rfl⟩ certificateBranch308 certificateBranch309
    (by decide +kernel) certificateBranch308Checked certificateBranch309Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch305 : Certificate 149 1467 991 :=
  .split ⟨67, of_decide_eq_true rfl⟩ certificateBranch306
    certificateBranch307

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch305Checked : Certificate.checkMask projection candidates clauses
    591668350623885258072841966691945043827622912
    95704415706418375170384189923982051328
    certificateBranch305 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    591668350623885258072841966691945043827622912
    95704415706418375170384189923982051328
    591668350623885258072842114265897633504035840
    95704415706418375317958142513658464256
    ⟨67, of_decide_eq_true rfl⟩ certificateBranch306 certificateBranch307
    (by decide +kernel) certificateBranch306Checked certificateBranch307Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch303 : Certificate 149 1467 991 :=
  .split ⟨128, of_decide_eq_true rfl⟩ certificateBranch304
    certificateBranch305

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch303Checked : Certificate.checkMask projection candidates clauses
    591668010341518337134378503317337612059411456
    95704415706418375170384189923982051328
    certificateBranch303 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    591668010341518337134378503317337612059411456
    95704415706418375170384189923982051328
    591668350623885258072841966691945043827622912
    435986782627356838633758797355750262784
    ⟨128, of_decide_eq_true rfl⟩ certificateBranch304 certificateBranch305
    (by decide +kernel) certificateBranch304Checked certificateBranch305Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch301 : Certificate 149 1467 991 :=
  .split ⟨121, of_decide_eq_true rfl⟩ certificateBranch302
    certificateBranch303

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch301Checked : Certificate.checkMask projection candidates clauses
    591668007683062345564546757509723491498722304
    95704415706418375170384189923982051328
    certificateBranch301 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    591668007683062345564546757509723491498722304
    95704415706418375170384189923982051328
    591668010341518337134378503317337612059411456
    98362871697988206916191804044542740480
    ⟨121, of_decide_eq_true rfl⟩ certificateBranch302 certificateBranch303
    (by decide +kernel) certificateBranch302Checked certificateBranch303Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch299 : Certificate 149 1467 991 :=
  .split ⟨145, of_decide_eq_true rfl⟩ certificateBranch300
    certificateBranch301

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch299Checked : Certificate.checkMask projection candidates clauses
    547066517286001099281475320964426768486761472
    95704415706418375170384189923982051328
    certificateBranch299 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    547066517286001099281475320964426768486761472
    95704415706418375170384189923982051328
    591668007683062345564546757509723491498722304
    44601586101476952701446606929486646994012160
    ⟨145, of_decide_eq_true rfl⟩ certificateBranch300 certificateBranch301
    (by decide +kernel) certificateBranch300Checked certificateBranch301Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch297 : Certificate 149 1467 991 :=
  .split ⟨139, of_decide_eq_true rfl⟩ certificateBranch298
    certificateBranch299

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch297Checked : Certificate.checkMask projection candidates clauses
    546369618998547017308302329768406507189699584
    95704415706418375170384189923982051328
    certificateBranch297 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618998547017308302329768406507189699584
    95704415706418375170384189923982051328
    547066517286001099281475320964426768486761472
    696993991869788391548161580210185279113216
    ⟨139, of_decide_eq_true rfl⟩ certificateBranch298 certificateBranch299
    (by decide +kernel) certificateBranch298Checked certificateBranch299Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch295 : Certificate 149 1467 991 :=
  .split ⟨19, of_decide_eq_true rfl⟩ certificateBranch296
    certificateBranch297

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch295Checked : Certificate.checkMask projection candidates clauses
    546369618998547017308302329768406507189175296
    95704415706418375170384189923982051328
    certificateBranch295 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618998547017308302329768406507189175296
    95704415706418375170384189923982051328
    546369618998547017308302329768406507189699584
    95704415706418375170384189923982575616
    ⟨19, of_decide_eq_true rfl⟩ certificateBranch296 certificateBranch297
    (by decide +kernel) certificateBranch296Checked certificateBranch297Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch293 : Certificate 149 1467 991 :=
  .split ⟨80, of_decide_eq_true rfl⟩ certificateBranch294
    certificateBranch295

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch293Checked : Certificate.checkMask projection candidates clauses
    546369618998547017307093403948791878014469120
    95704415706418375170384189923982051328
    certificateBranch293 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618998547017307093403948791878014469120
    95704415706418375170384189923982051328
    546369618998547017308302329768406507189175296
    95704415706419584096203804553156757504
    ⟨80, of_decide_eq_true rfl⟩ certificateBranch294 certificateBranch295
    (by decide +kernel) certificateBranch294Checked certificateBranch295Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch340 : Certificate 149 1467 991 :=
  (.reject ⟨657, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch340Checked : Certificate.checkMask projection candidates clauses
    546369629632370983586420387179248360257225728
    85070591740139048187153733441739294720
    certificateBranch340 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch292 : Certificate 149 1467 991 :=
  .split ⟨123, of_decide_eq_true rfl⟩ certificateBranch293
    certificateBranch340

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch292Checked : Certificate.checkMask projection candidates clauses
    546369618998547017307093403948791878014469120
    85070591740139048187153733441739294720
    certificateBranch292 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618998547017307093403948791878014469120
    85070591740139048187153733441739294720
    546369629632370983586420387179248360257225728
    95704415706418375170384189923982051328
    ⟨123, of_decide_eq_true rfl⟩ certificateBranch293 certificateBranch340
    (by decide +kernel) certificateBranch293Checked certificateBranch340Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch341 : Certificate 149 1467 991 :=
  (.reject ⟨631, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch341Checked : Certificate.checkMask projection candidates clauses
    546369618998547027210613718231834077207462912
    85070591730235527872870691242546300928
    certificateBranch341 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch291 : Certificate 149 1467 991 :=
  .split ⟨93, of_decide_eq_true rfl⟩ certificateBranch292
    certificateBranch341

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch291Checked : Certificate.checkMask projection candidates clauses
    546369618998547017307093403948791878014469120
    85070591730235527872870691242546300928
    certificateBranch291 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618998547017307093403948791878014469120
    85070591730235527872870691242546300928
    546369618998547027210613718231834077207462912
    85070591740139048187153733441739294720
    ⟨93, of_decide_eq_true rfl⟩ certificateBranch292 certificateBranch341
    (by decide +kernel) certificateBranch292Checked certificateBranch341Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch289 : Certificate 149 1467 991 :=
  .split ⟨30, of_decide_eq_true rfl⟩ certificateBranch290
    certificateBranch291

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch289Checked : Certificate.checkMask projection candidates clauses
    546369618998547017307093403948791876940727296
    85070591730235527872870691242546300928
    certificateBranch289 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618998547017307093403948791876940727296
    85070591730235527872870691242546300928
    546369618998547017307093403948791878014469120
    85070591730235527872870691243620042752
    ⟨30, of_decide_eq_true rfl⟩ certificateBranch290 certificateBranch291
    (by decide +kernel) certificateBranch290Checked certificateBranch291Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch287 : Certificate 149 1467 991 :=
  .split ⟨85, of_decide_eq_true rfl⟩ certificateBranch288
    certificateBranch289

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch287Checked : Certificate.checkMask projection candidates clauses
    546369618998547017268407777721123743350129664
    85070591730235527872870691242546300928
    certificateBranch287 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618998547017268407777721123743350129664
    85070591730235527872870691242546300928
    546369618998547017307093403948791876940727296
    85070591730274213499098359376136898560
    ⟨85, of_decide_eq_true rfl⟩ certificateBranch288 certificateBranch289
    (by decide +kernel) certificateBranch288Checked certificateBranch289Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch285 : Certificate 149 1467 991 :=
  .split ⟨112, of_decide_eq_true rfl⟩ certificateBranch286
    certificateBranch287

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch285Checked : Certificate.checkMask projection candidates clauses
    546369618993354720409872950092593247020909568
    85070591730235527872870691242546300928
    certificateBranch285 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618993354720409872950092593247020909568
    85070591730235527872870691242546300928
    546369618998547017268407777721123743350129664
    85075784027094062700499221738875521024
    ⟨112, of_decide_eq_true rfl⟩ certificateBranch286 certificateBranch287
    (by decide +kernel) certificateBranch286Checked certificateBranch287Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch283 : Certificate 149 1467 991 :=
  .split ⟨102, of_decide_eq_true rfl⟩ certificateBranch284
    certificateBranch285

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch283Checked : Certificate.checkMask projection candidates clauses
    546369618993349649807472037174987260208088064
    85070591730235527872870691242546300928
    certificateBranch283 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618993349649807472037174987260208088064
    85070591730235527872870691242546300928
    546369618993354720409872950092593247020909568
    85070596800837928785788297229359122432
    ⟨102, of_decide_eq_true rfl⟩ certificateBranch284 certificateBranch285
    (by decide +kernel) certificateBranch284Checked certificateBranch285Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch281 : Certificate 149 1467 991 :=
  .split ⟨110, of_decide_eq_true rfl⟩ certificateBranch282
    certificateBranch283

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch281Checked : Certificate.checkMask projection candidates clauses
    546369618992051575592838330267854636125783040
    85070591730235527872870691242546300928
    certificateBranch281 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618992051575592838330267854636125783040
    85070591730235527872870691242546300928
    546369618993349649807472037174987260208088064
    85071889804450161579777823866628605952
    ⟨110, of_decide_eq_true rfl⟩ certificateBranch282 certificateBranch283
    (by decide +kernel) certificateBranch282Checked certificateBranch283Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch279 : Certificate 149 1467 991 :=
  .split ⟨10, of_decide_eq_true rfl⟩ certificateBranch280
    certificateBranch281

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch279Checked : Certificate.checkMask projection candidates clauses
    546369618992051575592838330267854636125782016
    85070591730235527872870691242546300928
    certificateBranch279 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618992051575592838330267854636125782016
    85070591730235527872870691242546300928
    546369618992051575592838330267854636125783040
    85070591730235527872870691242546301952
    ⟨10, of_decide_eq_true rfl⟩ certificateBranch280 certificateBranch281
    (by decide +kernel) certificateBranch280Checked certificateBranch281Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch277 : Certificate 149 1467 991 :=
  .split ⟨106, of_decide_eq_true rfl⟩ certificateBranch278
    certificateBranch279

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch277Checked : Certificate.checkMask projection candidates clauses
    546369618991970445954423723586158847120637952
    85070591730235527872870691242546300928
    certificateBranch277 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618991970445954423723586158847120637952
    85070591730235527872870691242546300928
    546369618992051575592838330267854636125782016
    85070672859873942479552387031551444992
    ⟨106, of_decide_eq_true rfl⟩ certificateBranch278 certificateBranch279
    (by decide +kernel) certificateBranch278Checked certificateBranch279Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch275 : Certificate 149 1467 991 :=
  .split ⟨26, of_decide_eq_true rfl⟩ certificateBranch276
    certificateBranch277

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch275Checked : Certificate.checkMask projection candidates clauses
    546369618991970445954423723586158847053529088
    85070591730235527872870691242546300928
    certificateBranch275 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618991970445954423723586158847053529088
    85070591730235527872870691242546300928
    546369618991970445954423723586158847120637952
    85070591730235527872870691242613409792
    ⟨26, of_decide_eq_true rfl⟩ certificateBranch276 certificateBranch277
    (by decide +kernel) certificateBranch276Checked certificateBranch277Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch273 : Certificate 149 1467 991 :=
  .split ⟨64, of_decide_eq_true rfl⟩ certificateBranch274
    certificateBranch275

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch273Checked : Certificate.checkMask projection candidates clauses
    546369618991970445954423705139414773343977472
    85070591730235527872870691242546300928
    certificateBranch273 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546369618991970445954423705139414773343977472
    85070591730235527872870691242546300928
    546369618991970445954423723586158847053529088
    85070591730235527891317435316255852544
    ⟨64, of_decide_eq_true rfl⟩ certificateBranch274 certificateBranch275
    (by decide +kernel) certificateBranch274Checked certificateBranch275Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch342 : Certificate 149 1467 991 :=
  (.reject ⟨395, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch342Checked : Certificate.checkMask projection candidates clauses
    546369618991970445955028168049222087931330560
    85070591730234923409960883927958947840
    certificateBranch342 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
