/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateTable.Coverage13

/-! # Coverage certificate for the topology profiles -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert258 : Certificate 149 1467 991 :=
  .split ⟨47, of_decide_eq_true rfl⟩ cert259
    cert310

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert258Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200059415226409758627571813241323520
    cert258 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200059415226409758627571813241323520
    546368257862462192429602391158756789658320896
    1446200059415226409758627712550729678848
    ⟨47, of_decide_eq_true rfl⟩ cert259 cert310
    (by decide +kernel) cert259Checked cert310Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert311 : Certificate 149 1467 991 :=
  (.reject ⟨112, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert311Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052186742784
    1446200059415226409758627571813224546304
    cert311 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert257 : Certificate 149 1467 991 :=
  .split ⟨24, of_decide_eq_true rfl⟩ cert258
    cert311

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert257Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200059415226409758627571813224546304
    cert257 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200059415226409758627571813224546304
    546368257862462192429602391158616052186742784
    1446200059415226409758627571813241323520
    ⟨24, of_decide_eq_true rfl⟩ cert258 cert311
    (by decide +kernel) cert258Checked cert311Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert312 : Certificate 149 1467 991 :=
  (.reject ⟨80, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert312Checked : Certificate.checkMask projection candidates clauses
    546368257862462193667542430443996327069089792
    1446200059413988469719342191538325422080
    cert312 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert256 : Certificate 149 1467 991 :=
  .split ⟨90, of_decide_eq_true rfl⟩ cert257
    cert312

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert256Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200059413988469719342191538325422080
    cert256 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200059413988469719342191538325422080
    546368257862462193667542430443996327069089792
    1446200059415226409758627571813224546304
    ⟨90, of_decide_eq_true rfl⟩ cert257 cert312
    (by decide +kernel) cert257Checked cert312Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert313 : Certificate 149 1467 991 :=
  (.reject ⟨277, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert313Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158686420914143232
    1446200059413988469719342121169581244416
    cert313 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert255 : Certificate 149 1467 991 :=
  .split ⟨46, of_decide_eq_true rfl⟩ cert256
    cert313

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert255Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200059413988469719342121169581244416
    cert255 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200059413988469719342121169581244416
    546368257862462192429602391158686420914143232
    1446200059413988469719342191538325422080
    ⟨46, of_decide_eq_true rfl⟩ cert256 cert313
    (by decide +kernel) cert256Checked cert313Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert314 : Certificate 149 1467 991 :=
  (.reject ⟨227, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert314Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158620450216476672
    1446200059413988469719342116771534733312
    cert314 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert254 : Certificate 149 1467 991 :=
  .split ⟨42, of_decide_eq_true rfl⟩ cert255
    cert314

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert254Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200059413988469719342116771534733312
    cert254 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200059413988469719342116771534733312
    546368257862462192429602391158620450216476672
    1446200059413988469719342121169581244416
    ⟨42, of_decide_eq_true rfl⟩ cert255 cert314
    (by decide +kernel) cert255Checked cert314Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert315 : Certificate 149 1467 991 :=
  (.reject ⟨159, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert315Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616054317449216
    1446200059413988469719342116769387249664
    cert315 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert253 : Certificate 149 1467 991 :=
  .split ⟨31, of_decide_eq_true rfl⟩ cert254
    cert315

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert253Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200059413988469719342116769387249664
    cert253 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200059413988469719342116769387249664
    546368257862462192429602391158616054317449216
    1446200059413988469719342116771534733312
    ⟨31, of_decide_eq_true rfl⟩ cert254 cert315
    (by decide +kernel) cert254Checked cert315Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch263 : Certificate 149 1467 991 :=
  (.reject ⟨71, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch263Checked : Certificate.checkMask projection candidates clauses
    546369618991929876183456244657045779242811392
    85070632295053823169184534936816975872
    certificateBranch263 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch266 : Certificate 149 1467 991 :=
  (.reject ⟨97, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch266Checked : Certificate.checkMask projection candidates clauses
    546369618991970441002663547997893673745383424
    85070591730234615865843687042316503040
    certificateBranch266 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch268 : Certificate 149 1467 991 :=
  (.reject ⟨98, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch268Checked : Certificate.checkMask projection candidates clauses
    546369618991970441002663547997893673747480576
    85070591735186376022985208141910902784
    certificateBranch268 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch274 : Certificate 149 1467 991 :=
  (.reject ⟨493, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch274Checked : Certificate.checkMask projection candidates clauses
    546369618991970445954423705139414773343977472
    85070591730235527891317435316255852544
    certificateBranch274 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch276 : Certificate 149 1467 991 :=
  (.reject ⟨549, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch276Checked : Certificate.checkMask projection candidates clauses
    546369618991970445954423723586158847053529088
    85070591730235527872870691242613409792
    certificateBranch276 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch278 : Certificate 149 1467 991 :=
  (.reject ⟨118, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch278Checked : Certificate.checkMask projection candidates clauses
    546369618991970445954423723586158847120637952
    85070672859873942479552387031551444992
    certificateBranch278 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch280 : Certificate 149 1467 991 :=
  (.reject ⟨196, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch280Checked : Certificate.checkMask projection candidates clauses
    546369618992051575592838330267854636125782016
    85070591730235527872870691242546301952
    certificateBranch280 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch282 : Certificate 149 1467 991 :=
  (.reject ⟨34, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch282Checked : Certificate.checkMask projection candidates clauses
    546369618992051575592838330267854636125783040
    85071889804450161579777823866628605952
    certificateBranch282 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch284 : Certificate 149 1467 991 :=
  (.reject ⟨553, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch284Checked : Certificate.checkMask projection candidates clauses
    546369618993349649807472037174987260208088064
    85070596800837928785788297229359122432
    certificateBranch284 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch286 : Certificate 149 1467 991 :=
  (.reject ⟨554, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch286Checked : Certificate.checkMask projection candidates clauses
    546369618993354720409872950092593247020909568
    85075784027094062700499221738875521024
    certificateBranch286 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch288 : Certificate 149 1467 991 :=
  (.reject ⟨566, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch288Checked : Certificate.checkMask projection candidates clauses
    546369618998547017268407777721123743350129664
    85070591730274213499098359376136898560
    certificateBranch288 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch290 : Certificate 149 1467 991 :=
  (.reject ⟨442, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch290Checked : Certificate.checkMask projection candidates clauses
    546369618998547017307093403948791876940727296
    85070591730235527872870691243620042752
    certificateBranch290 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch294 : Certificate 149 1467 991 :=
  (.reject ⟨716, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch294Checked : Certificate.checkMask projection candidates clauses
    546369618998547017307093403948791878014469120
    95704415706419584096203804553156757504
    certificateBranch294 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch296 : Certificate 149 1467 991 :=
  (.reject ⟨414, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch296Checked : Certificate.checkMask projection candidates clauses
    546369618998547017308302329768406507189175296
    95704415706418375170384189923982575616
    certificateBranch296 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch298 : Certificate 149 1467 991 :=
  (.reject ⟨415, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch298Checked : Certificate.checkMask projection candidates clauses
    546369618998547017308302329768406507189699584
    696993991869788391548161580210185279113216
    certificateBranch298 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch300 : Certificate 149 1467 991 :=
  (.reject ⟨416, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch300Checked : Certificate.checkMask projection candidates clauses
    547066517286001099281475320964426768486761472
    44601586101476952701446606929486646994012160
    certificateBranch300 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch302 : Certificate 149 1467 991 :=
  (.reject ⟨717, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch302Checked : Certificate.checkMask projection candidates clauses
    591668007683062345564546757509723491498722304
    98362871697988206916191804044542740480
    certificateBranch302 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch304 : Certificate 149 1467 991 :=
  (.reject ⟨650, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch304Checked : Certificate.checkMask projection candidates clauses
    591668010341518337134378503317337612059411456
    435986782627356838633758797355750262784
    certificateBranch304 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch306 : Certificate 149 1467 991 :=
  (.reject ⟨86, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch306Checked : Certificate.checkMask projection candidates clauses
    591668350623885258072841966691945043827622912
    95704415706418375317958142513658464256
    certificateBranch306 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch308 : Certificate 149 1467 991 :=
  (.reject ⟨119, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch308Checked : Certificate.checkMask projection candidates clauses
    591668350623885258072842114265897633504035840
    95704415706418375207277678071401154560
    certificateBranch308 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch310 : Certificate 149 1467 991 :=
  (.reject ⟨350, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch310Checked : Certificate.checkMask projection candidates clauses
    591668350623885258072842151159385780923139072
    2787688854232034311067135168270969170298880
    certificateBranch310 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch312 : Certificate 149 1467 991 :=
  (.reject ⟨543, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch312Checked : Certificate.checkMask projection candidates clauses
    594455943773701585965534115943466826111386624
    776269149548295302097133404787518474240
    certificateBranch312 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch317 : Certificate 149 1467 991 :=
  (.reject ⟨349, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch317Checked : Certificate.checkMask projection candidates clauses
    594456624338435427842461042692681689647809536
    95704415706418375179679619554874755152
    certificateBranch317 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch321 : Certificate 149 1467 991 :=
  (.reject ⟨708, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch321Checked : Certificate.checkMask projection candidates clauses
    594456624338435427842461051916053726502585344
    95704415788122417763291354457455200336
    certificateBranch321 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch323 : Certificate 149 1467 991 :=
  (.reject ⟨710, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch323Checked : Certificate.checkMask projection candidates clauses
    594456624338435427842461051916062522595607552
    265845599248591649494978649377246283856
    certificateBranch323 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch329 : Certificate 149 1467 991 :=
  (.split ⟨2, of_decide_eq_true rfl⟩
    (.split ⟨29, of_decide_eq_true rfl⟩
      (.split ⟨61, of_decide_eq_true rfl⟩
        (.split ⟨98, of_decide_eq_true rfl⟩
          (.split ⟨7, of_decide_eq_true rfl⟩
            (.split ⟨104, of_decide_eq_true rfl⟩
              (.split ⟨120, of_decide_eq_true rfl⟩
                (.split ⟨90, of_decide_eq_true rfl⟩
                  (.split ⟨24, of_decide_eq_true rfl⟩
                    (.split ⟨42, of_decide_eq_true rfl⟩
                      (.split ⟨119, of_decide_eq_true rfl⟩
                        (.split ⟨111, of_decide_eq_true rfl⟩
                          (.split ⟨38, of_decide_eq_true rfl⟩
                            (.split ⟨48, of_decide_eq_true rfl⟩
                              (.split ⟨125, of_decide_eq_true rfl⟩
                                (.split ⟨108, of_decide_eq_true rfl⟩
                                  (.split ⟨5, of_decide_eq_true rfl⟩
                                    (.split ⟨52, of_decide_eq_true rfl⟩
                                      (.split ⟨146, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.split ⟨134, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨23, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1232, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1258, of_decide_eq_true rfl⟩))
                                        (.reject ⟨306, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1236, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1262, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.reject ⟨353, of_decide_eq_true rfl⟩)
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.accept ⟨1266, of_decide_eq_true rfl⟩)
                                        (.reject ⟨729, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨440, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨109, of_decide_eq_true rfl⟩))
                                        (.reject ⟨434, of_decide_eq_true rfl⟩))
                                        (.reject ⟨426, of_decide_eq_true rfl⟩))
                                        (.reject ⟨363, of_decide_eq_true rfl⟩))
                                        (.reject ⟨367, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨46, of_decide_eq_true rfl⟩
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1304, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1330, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1308, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1334, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.reject ⟨353, of_decide_eq_true rfl⟩)
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.accept ⟨1338, of_decide_eq_true rfl⟩)
                                        (.reject ⟨729, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨440, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨552, of_decide_eq_true rfl⟩))
                                        (.split ⟨60, of_decide_eq_true rfl⟩
                                        (.reject ⟨195, of_decide_eq_true rfl⟩)
                                        (.split ⟨15, of_decide_eq_true rfl⟩
                                        (.reject ⟨31, of_decide_eq_true rfl⟩)
                                        (.split ⟨14, of_decide_eq_true rfl⟩
                                        (.reject ⟨56, of_decide_eq_true rfl⟩)
                                        (.split ⟨144, of_decide_eq_true rfl⟩
                                        (.reject ⟨88, of_decide_eq_true rfl⟩)
                                        (.split ⟨62, of_decide_eq_true rfl⟩
                                        (.reject ⟨335, of_decide_eq_true rfl⟩)
                                        (.split ⟨3, of_decide_eq_true rfl⟩
                                        (.split ⟨103, of_decide_eq_true rfl⟩
                                        (.reject ⟨343, of_decide_eq_true rfl⟩)
                                        (.split ⟨114, of_decide_eq_true rfl⟩
                                        (.reject ⟨344, of_decide_eq_true rfl⟩)
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.reject ⟨426, of_decide_eq_true rfl⟩)
                                        (.split ⟨32, of_decide_eq_true rfl⟩
                                        (.reject ⟨361, of_decide_eq_true rfl⟩)
                                        (.split ⟨47, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.reject ⟨363, of_decide_eq_true rfl⟩)
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.reject ⟨544, of_decide_eq_true rfl⟩)
                                        (.split ⟨37, of_decide_eq_true rfl⟩
                                        (.reject ⟨614, of_decide_eq_true rfl⟩)
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.accept ⟨1375, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1381, of_decide_eq_true rfl⟩))
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.accept ⟨1407, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1411, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.reject ⟨353, of_decide_eq_true rfl⟩)
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨16, of_decide_eq_true rfl⟩
                                        (.reject ⟨57, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.accept ⟨1415, of_decide_eq_true rfl⟩)
                                        (.reject ⟨729, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨440, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨615, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨283, of_decide_eq_true rfl⟩))))))
                                        (.reject ⟨336, of_decide_eq_true rfl⟩))))))))
                                        (.reject ⟨305, of_decide_eq_true rfl⟩))
                                        (.reject ⟨272, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨654, of_decide_eq_true rfl⟩))
                                        (.reject ⟨733, of_decide_eq_true rfl⟩))
                                        (.reject ⟨84, of_decide_eq_true rfl⟩))
                                        (.reject ⟨491, of_decide_eq_true rfl⟩))
                                        (.reject ⟨413, of_decide_eq_true rfl⟩))
                                        (.reject ⟨302, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨34, of_decide_eq_true rfl⟩
                                        (.reject ⟨760, of_decide_eq_true rfl⟩)
                                        (.split ⟨44, of_decide_eq_true rfl⟩
                                        (.reject ⟨761, of_decide_eq_true rfl⟩)
                                        (.split ⟨53, of_decide_eq_true rfl⟩
                                        (.reject ⟨236, of_decide_eq_true rfl⟩)
                                        (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.reject ⟨762, of_decide_eq_true rfl⟩)
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.reject ⟨765, of_decide_eq_true rfl⟩)
                                        (.split ⟨134, of_decide_eq_true rfl⟩
                                        (.reject ⟨733, of_decide_eq_true rfl⟩)
                                        (.split ⟨68, of_decide_eq_true rfl⟩
                                        (.reject ⟨723, of_decide_eq_true rfl⟩)
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.reject ⟨725, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.reject ⟨542, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1250, of_decide_eq_true rfl⟩)
                                        (.reject ⟨426, of_decide_eq_true rfl⟩))
                                        (.reject ⟨363, of_decide_eq_true rfl⟩))
                                        (.reject ⟨367, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨46, of_decide_eq_true rfl⟩
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1322, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1397, of_decide_eq_true rfl⟩))
                                        (.reject ⟨301, of_decide_eq_true rfl⟩))
                                        (.reject ⟨305, of_decide_eq_true rfl⟩))
                                        (.reject ⟨272, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))))))))))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.reject ⟨451, of_decide_eq_true rfl⟩)))
                                      (.reject ⟨307, of_decide_eq_true rfl⟩))
                                    (.reject ⟨21, of_decide_eq_true rfl⟩))
                                  (.split ⟨115, of_decide_eq_true rfl⟩
                                    (.reject ⟨85, of_decide_eq_true rfl⟩)
                                    (.split ⟨60, of_decide_eq_true rfl⟩
                                      (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨46, of_decide_eq_true rfl⟩
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨77, of_decide_eq_true rfl⟩
                                        (.split ⟨12, of_decide_eq_true rfl⟩
                                        (.split ⟨3, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨146, of_decide_eq_true rfl⟩
                                        (.reject ⟨529, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨70, of_decide_eq_true rfl⟩
                                        (.reject ⟨583, of_decide_eq_true rfl⟩)
                                        (.split ⟨134, of_decide_eq_true rfl⟩
                                        (.reject ⟨588, of_decide_eq_true rfl⟩)
                                        (.split ⟨107, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨617, of_decide_eq_true rfl⟩)
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨68, of_decide_eq_true rfl⟩
                                        (.reject ⟨723, of_decide_eq_true rfl⟩)
                                        (.split ⟨44, of_decide_eq_true rfl⟩
                                        (.reject ⟨623, of_decide_eq_true rfl⟩)
                                        (.split ⟨53, of_decide_eq_true rfl⟩
                                        (.reject ⟨236, of_decide_eq_true rfl⟩)
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.reject ⟨725, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.reject ⟨542, of_decide_eq_true rfl⟩)
                                        (.split ⟨140, of_decide_eq_true rfl⟩
                                        (.split ⟨34, of_decide_eq_true rfl⟩
                                        (.reject ⟨760, of_decide_eq_true rfl⟩)
                                        (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.reject ⟨762, of_decide_eq_true rfl⟩)
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.reject ⟨765, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨1254, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1326, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨749, of_decide_eq_true rfl⟩)))))))
                                        (.reject ⟨653, of_decide_eq_true rfl⟩))
                                        (.reject ⟨619, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨589, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨451, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨353, of_decide_eq_true rfl⟩))
                                        (.reject ⟨441, of_decide_eq_true rfl⟩))
                                        (.reject ⟨8, of_decide_eq_true rfl⟩))
                                        (.reject ⟨51, of_decide_eq_true rfl⟩))
                                        (.reject ⟨379, of_decide_eq_true rfl⟩))
                                        (.reject ⟨364, of_decide_eq_true rfl⟩))
                                        (.reject ⟨301, of_decide_eq_true rfl⟩))
                                        (.reject ⟨305, of_decide_eq_true rfl⟩))
                                        (.reject ⟨281, of_decide_eq_true rfl⟩))
                                        (.reject ⟨195, of_decide_eq_true rfl⟩))
                                        (.reject ⟨150, of_decide_eq_true rfl⟩))
                                      (.reject ⟨101, of_decide_eq_true rfl⟩))))
                                (.reject ⟨663, of_decide_eq_true rfl⟩))
                              (.reject ⟨294, of_decide_eq_true rfl⟩))
                            (.reject ⟨180, of_decide_eq_true rfl⟩))
                          (.reject ⟨563, of_decide_eq_true rfl⟩))
                        (.reject ⟨562, of_decide_eq_true rfl⟩))
                      (.reject ⟨217, of_decide_eq_true rfl⟩))
                    (.reject ⟨112, of_decide_eq_true rfl⟩))
                  (.split ⟨46, of_decide_eq_true rfl⟩
                    (.reject ⟨80, of_decide_eq_true rfl⟩)
                    (.split ⟨47, of_decide_eq_true rfl⟩
                      (.reject ⟨81, of_decide_eq_true rfl⟩)
                      (.split ⟨32, of_decide_eq_true rfl⟩
                        (.reject ⟨275, of_decide_eq_true rfl⟩)
                        (.split ⟨71, of_decide_eq_true rfl⟩
                          (.reject ⟨278, of_decide_eq_true rfl⟩)
                          (.split ⟨31, of_decide_eq_true rfl⟩
                            (.reject ⟨284, of_decide_eq_true rfl⟩)
                            (.split ⟨62, of_decide_eq_true rfl⟩
                              (.reject ⟨158, of_decide_eq_true rfl⟩)
                              (.split ⟨15, of_decide_eq_true rfl⟩
                                (.reject ⟨93, of_decide_eq_true rfl⟩)
                                (.split ⟨14, of_decide_eq_true rfl⟩
                                  (.reject ⟨56, of_decide_eq_true rfl⟩)
                                  (.split ⟨144, of_decide_eq_true rfl⟩
                                    (.reject ⟨88, of_decide_eq_true rfl⟩)
                                    (.split ⟨28, of_decide_eq_true rfl⟩
                                      (.split ⟨113, of_decide_eq_true rfl⟩
                                        (.reject ⟨282, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨103, of_decide_eq_true rfl⟩
                                        (.reject ⟨343, of_decide_eq_true rfl⟩)
                                        (.split ⟨114, of_decide_eq_true rfl⟩
                                        (.reject ⟨344, of_decide_eq_true rfl⟩)
                                        (.split ⟨60, of_decide_eq_true rfl⟩
                                        (.reject ⟨460, of_decide_eq_true rfl⟩)
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.reject ⟨461, of_decide_eq_true rfl⟩)
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.reject ⟨365, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨367, of_decide_eq_true rfl⟩)
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.reject ⟨426, of_decide_eq_true rfl⟩)
                                        (.split ⟨119, of_decide_eq_true rfl⟩
                                        (.reject ⟨465, of_decide_eq_true rfl⟩)
                                        (.split ⟨111, of_decide_eq_true rfl⟩
                                        (.reject ⟨168, of_decide_eq_true rfl⟩)
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.reject ⟨466, of_decide_eq_true rfl⟩)
                                        (.split ⟨24, of_decide_eq_true rfl⟩
                                        (.reject ⟨469, of_decide_eq_true rfl⟩)
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.reject ⟨544, of_decide_eq_true rfl⟩)
                                        (.split ⟨75, of_decide_eq_true rfl⟩
                                        (.reject ⟨595, of_decide_eq_true rfl⟩)
                                        (.split ⟨37, of_decide_eq_true rfl⟩
                                        (.reject ⟨368, of_decide_eq_true rfl⟩)
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨146, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨5, of_decide_eq_true rfl⟩
                                        (.split ⟨108, of_decide_eq_true rfl⟩
                                        (.split ⟨52, of_decide_eq_true rfl⟩
                                        (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.split ⟨134, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨42, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.accept ⟨1378, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1384, of_decide_eq_true rfl⟩))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨225, of_decide_eq_true rfl⟩))
                                        (.reject ⟨113, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.reject ⟨353, of_decide_eq_true rfl⟩)
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨16, of_decide_eq_true rfl⟩
                                        (.reject ⟨57, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.accept ⟨1418, of_decide_eq_true rfl⟩)
                                        (.reject ⟨447, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨440, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨654, of_decide_eq_true rfl⟩))
                                        (.reject ⟨733, of_decide_eq_true rfl⟩))
                                        (.reject ⟨84, of_decide_eq_true rfl⟩))
                                        (.reject ⟨491, of_decide_eq_true rfl⟩))
                                        (.reject ⟨413, of_decide_eq_true rfl⟩))
                                        (.reject ⟨307, of_decide_eq_true rfl⟩))
                                        (.reject ⟨101, of_decide_eq_true rfl⟩))
                                        (.reject ⟨16, of_decide_eq_true rfl⟩))
                                        (.reject ⟨169, of_decide_eq_true rfl⟩))
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.reject ⟨99, of_decide_eq_true rfl⟩)
                                        (.split ⟨23, of_decide_eq_true rfl⟩
                                        (.reject ⟨79, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨42, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨48, of_decide_eq_true rfl⟩
                                        (.reject ⟨600, of_decide_eq_true rfl⟩)
                                        (.split ⟨34, of_decide_eq_true rfl⟩
                                        (.reject ⟨291, of_decide_eq_true rfl⟩)
                                        (.split ⟨142, of_decide_eq_true rfl⟩
                                        (.reject ⟨170, of_decide_eq_true rfl⟩)
                                        (.split ⟨44, of_decide_eq_true rfl⟩
                                        (.reject ⟨292, of_decide_eq_true rfl⟩)
                                        (.split ⟨53, of_decide_eq_true rfl⟩
                                        (.reject ⟨236, of_decide_eq_true rfl⟩)
                                        (.split ⟨68, of_decide_eq_true rfl⟩
                                        (.reject ⟨293, of_decide_eq_true rfl⟩)
                                        (.split ⟨107, of_decide_eq_true rfl⟩
                                        (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.reject ⟨762, of_decide_eq_true rfl⟩)
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.reject ⟨765, of_decide_eq_true rfl⟩)
                                        (.split ⟨134, of_decide_eq_true rfl⟩
                                        (.reject ⟨733, of_decide_eq_true rfl⟩)
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.reject ⟨725, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.reject ⟨542, of_decide_eq_true rfl⟩)
                                        (.split ⟨108, of_decide_eq_true rfl⟩
                                        (.accept ⟨1400, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1404, of_decide_eq_true rfl⟩)))))))
                                        (.reject ⟨758, of_decide_eq_true rfl⟩))))))))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.reject ⟨225, of_decide_eq_true rfl⟩))
                                        (.reject ⟨451, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨615, of_decide_eq_true rfl⟩))))))))))))))))
                                        (.reject ⟨301, of_decide_eq_true rfl⟩))
                                        (.reject ⟨305, of_decide_eq_true rfl⟩)))
                                      (.reject ⟨147, of_decide_eq_true rfl⟩))))))))))))
                (.reject ⟨639, of_decide_eq_true rfl⟩))
              (.reject ⟨546, of_decide_eq_true rfl⟩))
            (.reject ⟨28, of_decide_eq_true rfl⟩))
          (.reject ⟨532, of_decide_eq_true rfl⟩))
        (.reject ⟨341, of_decide_eq_true rfl⟩))
      (.reject ⟨151, of_decide_eq_true rfl⟩))
    (.reject ⟨0, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch329Checked : Certificate.checkMask projection candidates clauses
    594456794479618888311692783603366238479713280
    348544848791866216321112342922104186088016
    certificateBranch329 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch330 : Certificate 149 1467 991 :=
  (.split ⟨108, of_decide_eq_true rfl⟩
    (.split ⟨5, of_decide_eq_true rfl⟩
      (.split ⟨38, of_decide_eq_true rfl⟩
        (.split ⟨17, of_decide_eq_true rfl⟩
          (.split ⟨70, of_decide_eq_true rfl⟩
            (.split ⟨101, of_decide_eq_true rfl⟩
              (.split ⟨134, of_decide_eq_true rfl⟩
                (.split ⟨146, of_decide_eq_true rfl⟩
                  (.split ⟨50, of_decide_eq_true rfl⟩
                    (.split ⟨52, of_decide_eq_true rfl⟩
                      (.split ⟨20, of_decide_eq_true rfl⟩
                        (.split ⟨136, of_decide_eq_true rfl⟩
                          (.split ⟨90, of_decide_eq_true rfl⟩
                            (.split ⟨24, of_decide_eq_true rfl⟩
                              (.split ⟨42, of_decide_eq_true rfl⟩
                                (.split ⟨119, of_decide_eq_true rfl⟩
                                  (.split ⟨111, of_decide_eq_true rfl⟩
                                    (.split ⟨48, of_decide_eq_true rfl⟩
                                      (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨98, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨29, of_decide_eq_true rfl⟩
                                        (.split ⟨120, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨23, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨124, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1270, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1284, of_decide_eq_true rfl⟩))
                                        (.reject ⟨655, of_decide_eq_true rfl⟩))
                                        (.reject ⟨647, of_decide_eq_true rfl⟩))
                                        (.reject ⟨306, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1274, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1288, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨109, of_decide_eq_true rfl⟩))
                                        (.reject ⟨434, of_decide_eq_true rfl⟩))
                                        (.reject ⟨426, of_decide_eq_true rfl⟩))
                                        (.reject ⟨363, of_decide_eq_true rfl⟩))
                                        (.reject ⟨367, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨46, of_decide_eq_true rfl⟩
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨124, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1342, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1356, of_decide_eq_true rfl⟩))
                                        (.reject ⟨655, of_decide_eq_true rfl⟩))
                                        (.reject ⟨647, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1346, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1360, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨552, of_decide_eq_true rfl⟩))
                                        (.split ⟨60, of_decide_eq_true rfl⟩
                                        (.reject ⟨195, of_decide_eq_true rfl⟩)
                                        (.split ⟨15, of_decide_eq_true rfl⟩
                                        (.reject ⟨31, of_decide_eq_true rfl⟩)
                                        (.split ⟨14, of_decide_eq_true rfl⟩
                                        (.reject ⟨56, of_decide_eq_true rfl⟩)
                                        (.split ⟨16, of_decide_eq_true rfl⟩
                                        (.reject ⟨57, of_decide_eq_true rfl⟩)
                                        (.split ⟨144, of_decide_eq_true rfl⟩
                                        (.reject ⟨88, of_decide_eq_true rfl⟩)
                                        (.split ⟨62, of_decide_eq_true rfl⟩
                                        (.reject ⟨335, of_decide_eq_true rfl⟩)
                                        (.split ⟨3, of_decide_eq_true rfl⟩
                                        (.split ⟨103, of_decide_eq_true rfl⟩
                                        (.reject ⟨343, of_decide_eq_true rfl⟩)
                                        (.split ⟨114, of_decide_eq_true rfl⟩
                                        (.reject ⟨344, of_decide_eq_true rfl⟩)
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.reject ⟨426, of_decide_eq_true rfl⟩)
                                        (.split ⟨32, of_decide_eq_true rfl⟩
                                        (.reject ⟨361, of_decide_eq_true rfl⟩)
                                        (.split ⟨47, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.reject ⟨363, of_decide_eq_true rfl⟩)
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.reject ⟨544, of_decide_eq_true rfl⟩)
                                        (.split ⟨37, of_decide_eq_true rfl⟩
                                        (.reject ⟨614, of_decide_eq_true rfl⟩)
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨124, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1423, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1443, of_decide_eq_true rfl⟩))
                                        (.reject ⟨655, of_decide_eq_true rfl⟩))
                                        (.reject ⟨647, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1429, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1447, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨615, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨283, of_decide_eq_true rfl⟩))))))
                                        (.reject ⟨336, of_decide_eq_true rfl⟩)))))))))
                                        (.reject ⟨305, of_decide_eq_true rfl⟩))
                                        (.reject ⟨272, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨642, of_decide_eq_true rfl⟩))
                                        (.reject ⟨153, of_decide_eq_true rfl⟩))
                                        (.reject ⟨138, of_decide_eq_true rfl⟩))
                                        (.reject ⟨133, of_decide_eq_true rfl⟩))
                                        (.reject ⟨28, of_decide_eq_true rfl⟩))
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.reject ⟨354, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨23, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1292, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1296, of_decide_eq_true rfl⟩))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.reject ⟨353, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1300, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨109, of_decide_eq_true rfl⟩))
                                        (.reject ⟨434, of_decide_eq_true rfl⟩))
                                        (.reject ⟨426, of_decide_eq_true rfl⟩))
                                        (.reject ⟨363, of_decide_eq_true rfl⟩))
                                        (.reject ⟨367, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨46, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨23, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1364, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1368, of_decide_eq_true rfl⟩))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨109, of_decide_eq_true rfl⟩))
                                        (.reject ⟨437, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.reject ⟨353, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1372, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨552, of_decide_eq_true rfl⟩))
                                        (.split ⟨60, of_decide_eq_true rfl⟩
                                        (.reject ⟨195, of_decide_eq_true rfl⟩)
                                        (.split ⟨15, of_decide_eq_true rfl⟩
                                        (.reject ⟨31, of_decide_eq_true rfl⟩)
                                        (.split ⟨14, of_decide_eq_true rfl⟩
                                        (.reject ⟨56, of_decide_eq_true rfl⟩)
                                        (.split ⟨16, of_decide_eq_true rfl⟩
                                        (.reject ⟨57, of_decide_eq_true rfl⟩)
                                        (.split ⟨144, of_decide_eq_true rfl⟩
                                        (.reject ⟨88, of_decide_eq_true rfl⟩)
                                        (.split ⟨62, of_decide_eq_true rfl⟩
                                        (.reject ⟨335, of_decide_eq_true rfl⟩)
                                        (.split ⟨3, of_decide_eq_true rfl⟩
                                        (.split ⟨103, of_decide_eq_true rfl⟩
                                        (.reject ⟨343, of_decide_eq_true rfl⟩)
                                        (.split ⟨114, of_decide_eq_true rfl⟩
                                        (.reject ⟨344, of_decide_eq_true rfl⟩)
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.reject ⟨426, of_decide_eq_true rfl⟩)
                                        (.split ⟨32, of_decide_eq_true rfl⟩
                                        (.reject ⟨361, of_decide_eq_true rfl⟩)
                                        (.split ⟨47, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.reject ⟨363, of_decide_eq_true rfl⟩)
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.reject ⟨544, of_decide_eq_true rfl⟩)
                                        (.split ⟨37, of_decide_eq_true rfl⟩
                                        (.reject ⟨614, of_decide_eq_true rfl⟩)
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨23, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1451, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1457, of_decide_eq_true rfl⟩))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨109, of_decide_eq_true rfl⟩))
                                        (.reject ⟨437, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.reject ⟨353, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1461, of_decide_eq_true rfl⟩)))))))
                                        (.reject ⟨283, of_decide_eq_true rfl⟩))))))
                                        (.reject ⟨336, of_decide_eq_true rfl⟩)))))))))
                                        (.reject ⟨272, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨306, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.reject ⟨730, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨663, of_decide_eq_true rfl⟩))
                                      (.reject ⟨294, of_decide_eq_true rfl⟩))
                                    (.reject ⟨563, of_decide_eq_true rfl⟩))
                                  (.reject ⟨562, of_decide_eq_true rfl⟩))
                                (.reject ⟨217, of_decide_eq_true rfl⟩))
                              (.reject ⟨112, of_decide_eq_true rfl⟩))
                            (.split ⟨46, of_decide_eq_true rfl⟩
                              (.reject ⟨80, of_decide_eq_true rfl⟩)
                              (.split ⟨47, of_decide_eq_true rfl⟩
                                (.reject ⟨81, of_decide_eq_true rfl⟩)
                                (.split ⟨32, of_decide_eq_true rfl⟩
                                  (.reject ⟨275, of_decide_eq_true rfl⟩)
                                  (.split ⟨51, of_decide_eq_true rfl⟩
                                    (.split ⟨71, of_decide_eq_true rfl⟩
                                      (.reject ⟨278, of_decide_eq_true rfl⟩)
                                      (.split ⟨31, of_decide_eq_true rfl⟩
                                        (.reject ⟨284, of_decide_eq_true rfl⟩)
                                        (.split ⟨62, of_decide_eq_true rfl⟩
                                        (.reject ⟨158, of_decide_eq_true rfl⟩)
                                        (.split ⟨15, of_decide_eq_true rfl⟩
                                        (.reject ⟨93, of_decide_eq_true rfl⟩)
                                        (.split ⟨14, of_decide_eq_true rfl⟩
                                        (.reject ⟨56, of_decide_eq_true rfl⟩)
                                        (.split ⟨16, of_decide_eq_true rfl⟩
                                        (.reject ⟨57, of_decide_eq_true rfl⟩)
                                        (.split ⟨144, of_decide_eq_true rfl⟩
                                        (.reject ⟨88, of_decide_eq_true rfl⟩)
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨113, of_decide_eq_true rfl⟩
                                        (.reject ⟨282, of_decide_eq_true rfl⟩)
                                        (.split ⟨103, of_decide_eq_true rfl⟩
                                        (.reject ⟨343, of_decide_eq_true rfl⟩)
                                        (.split ⟨114, of_decide_eq_true rfl⟩
                                        (.reject ⟨344, of_decide_eq_true rfl⟩)
                                        (.split ⟨60, of_decide_eq_true rfl⟩
                                        (.reject ⟨460, of_decide_eq_true rfl⟩)
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.reject ⟨461, of_decide_eq_true rfl⟩)
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.reject ⟨365, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨367, of_decide_eq_true rfl⟩)
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.reject ⟨426, of_decide_eq_true rfl⟩)
                                        (.split ⟨119, of_decide_eq_true rfl⟩
                                        (.reject ⟨465, of_decide_eq_true rfl⟩)
                                        (.split ⟨111, of_decide_eq_true rfl⟩
                                        (.reject ⟨168, of_decide_eq_true rfl⟩)
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.reject ⟨466, of_decide_eq_true rfl⟩)
                                        (.split ⟨24, of_decide_eq_true rfl⟩
                                        (.reject ⟨469, of_decide_eq_true rfl⟩)
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.reject ⟨544, of_decide_eq_true rfl⟩)
                                        (.split ⟨75, of_decide_eq_true rfl⟩
                                        (.reject ⟨595, of_decide_eq_true rfl⟩)
                                        (.split ⟨37, of_decide_eq_true rfl⟩
                                        (.reject ⟨368, of_decide_eq_true rfl⟩)
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨98, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨48, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨23, of_decide_eq_true rfl⟩
                                        (.split ⟨33, of_decide_eq_true rfl⟩
                                        (.split ⟨29, of_decide_eq_true rfl⟩
                                        (.split ⟨42, of_decide_eq_true rfl⟩
                                        (.split ⟨120, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.accept ⟨1426, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1432, of_decide_eq_true rfl⟩))
                                        (.reject ⟨642, of_decide_eq_true rfl⟩))
                                        (.reject ⟨220, of_decide_eq_true rfl⟩))
                                        (.reject ⟨153, of_decide_eq_true rfl⟩))
                                        (.reject ⟨136, of_decide_eq_true rfl⟩))
                                        (.reject ⟨109, of_decide_eq_true rfl⟩))
                                        (.reject ⟨132, of_decide_eq_true rfl⟩))
                                        (.reject ⟨130, of_decide_eq_true rfl⟩))
                                        (.reject ⟨113, of_decide_eq_true rfl⟩))
                                        (.reject ⟨138, of_decide_eq_true rfl⟩))
                                        (.reject ⟨133, of_decide_eq_true rfl⟩))
                                        (.reject ⟨28, of_decide_eq_true rfl⟩))
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.reject ⟨354, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨48, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨23, of_decide_eq_true rfl⟩
                                        (.split ⟨33, of_decide_eq_true rfl⟩
                                        (.split ⟨42, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨1454, of_decide_eq_true rfl⟩)
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.reject ⟨225, of_decide_eq_true rfl⟩))
                                        (.reject ⟨136, of_decide_eq_true rfl⟩))
                                        (.reject ⟨109, of_decide_eq_true rfl⟩))
                                        (.reject ⟨132, of_decide_eq_true rfl⟩))
                                        (.reject ⟨130, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.reject ⟨113, of_decide_eq_true rfl⟩)
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.reject ⟨353, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1464, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨730, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨615, of_decide_eq_true rfl⟩)))))))))))))))))
                                        (.reject ⟨147, of_decide_eq_true rfl⟩)))))))))
                                    (.reject ⟨117, of_decide_eq_true rfl⟩))))))
                          (.reject ⟨733, of_decide_eq_true rfl⟩))
                        (.reject ⟨413, of_decide_eq_true rfl⟩))
                      (.reject ⟨307, of_decide_eq_true rfl⟩))
                    (.reject ⟨300, of_decide_eq_true rfl⟩))
                  (.reject ⟨146, of_decide_eq_true rfl⟩))
                (.reject ⟨144, of_decide_eq_true rfl⟩))
              (.reject ⟨143, of_decide_eq_true rfl⟩))
            (.reject ⟨142, of_decide_eq_true rfl⟩))
          (.reject ⟨131, of_decide_eq_true rfl⟩))
        (.reject ⟨91, of_decide_eq_true rfl⟩))
      (.reject ⟨21, of_decide_eq_true rfl⟩))
    (.reject ⟨65, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch330Checked : Certificate.checkMask projection candidates clauses
    594456794479618888311692783603366238613931008
    348544848791866216321112342922104051870288
    certificateBranch330 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch328 : Certificate 149 1467 991 :=
  .split ⟨27, of_decide_eq_true rfl⟩ certificateBranch329
    certificateBranch330

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch328Checked : Certificate.checkMask projection candidates clauses
    594456794479618888311692783603366238479713280
    348544848791866216321112342922104051870288
    certificateBranch328 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    594456794479618888311692783603366238479713280
    348544848791866216321112342922104051870288
    594456794479618888311692783603366238613931008
    348544848791866216321112342922104186088016
    ⟨27, of_decide_eq_true rfl⟩ certificateBranch329 certificateBranch330
    (by decide +kernel) certificateBranch329Checked certificateBranch330Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch331 : Certificate 149 1467 991 :=
  (.reject ⟨743, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch331Checked : Certificate.checkMask projection candidates clauses
    594805243623345929298279279201376369128244224
    95705064825229734616744911973403339344
    certificateBranch331 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch327 : Certificate 149 1467 991 :=
  .split ⟨138, of_decide_eq_true rfl⟩ certificateBranch328
    certificateBranch331

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch327Checked : Certificate.checkMask projection candidates clauses
    594456794479618888311692783603366238479713280
    95705064825229734616744911973403339344
    certificateBranch327 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    594456794479618888311692783603366238479713280
    95705064825229734616744911973403339344
    594805243623345929298279279201376369128244224
    348544848791866216321112342922104051870288
    ⟨138, of_decide_eq_true rfl⟩ certificateBranch328 certificateBranch331
    (by decide +kernel) certificateBranch328Checked certificateBranch331Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch332 : Certificate 149 1467 991 :=
  (.reject ⟨697, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch332Checked : Certificate.checkMask projection candidates clauses
    594456794480267925419009637056932550520865792
    95704415788122417763291345661362186832
    certificateBranch332 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
