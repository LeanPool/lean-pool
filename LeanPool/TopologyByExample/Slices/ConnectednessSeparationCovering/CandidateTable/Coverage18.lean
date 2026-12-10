/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateTable.Coverage17

/-! # Coverage certificate for the topology profiles -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch452 : Certificate 149 1467 991 :=
  (.reject ⟨543, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch452Checked : Certificate.checkMask projection candidates clauses
    103230000276083709102164285922919232211789328
    680564733841876929287932456298627465248
    certificateBranch452 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch454 : Certificate 149 1467 991 :=
  (.reject ⟨349, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch454Checked : Certificate.checkMask projection candidates clauses
    103230680840817550979091212672134095748212240
    2370406613471945818144
    certificateBranch454 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch456 : Certificate 149 1467 991 :=
  (.reject ⟨520, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch456Checked : Certificate.checkMask projection candidates clauses
    103230680840817550979091221895506132602988048
    2361183241435091042400
    certificateBranch456 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch457 : Certificate 149 1467 991 :=
  (.split ⟨80, of_decide_eq_true rfl⟩
    (.reject ⟨25, of_decide_eq_true rfl⟩)
    (.split ⟨19, of_decide_eq_true rfl⟩
      (.reject ⟨414, of_decide_eq_true rfl⟩)
      (.split ⟨139, of_decide_eq_true rfl⟩
        (.reject ⟨415, of_decide_eq_true rfl⟩)
        (.split ⟨145, of_decide_eq_true rfl⟩
          (.reject ⟨416, of_decide_eq_true rfl⟩)
          (.split ⟨121, of_decide_eq_true rfl⟩
            (.reject ⟨339, of_decide_eq_true rfl⟩)
            (.split ⟨134, of_decide_eq_true rfl⟩
              (.reject ⟨588, of_decide_eq_true rfl⟩)
              (.split ⟨37, of_decide_eq_true rfl⟩
                (.reject ⟨614, of_decide_eq_true rfl⟩)
                (.split ⟨135, of_decide_eq_true rfl⟩
                  (.reject ⟨620, of_decide_eq_true rfl⟩)
                  (.split ⟨95, of_decide_eq_true rfl⟩
                    (.reject ⟨646, of_decide_eq_true rfl⟩)
                    (.split ⟨12, of_decide_eq_true rfl⟩
                      (.reject ⟨653, of_decide_eq_true rfl⟩)
                      (.split ⟨77, of_decide_eq_true rfl⟩
                        (.reject ⟨51, of_decide_eq_true rfl⟩)
                        (.split ⟨59, of_decide_eq_true rfl⟩
                          (.reject ⟨375, of_decide_eq_true rfl⟩)
                          (.split ⟨43, of_decide_eq_true rfl⟩
                            (.reject ⟨708, of_decide_eq_true rfl⟩)
                            (.split ⟨109, of_decide_eq_true rfl⟩
                              (.reject ⟨53, of_decide_eq_true rfl⟩)
                              (.split ⟨68, of_decide_eq_true rfl⟩
                                (.reject ⟨723, of_decide_eq_true rfl⟩)
                                (.split ⟨101, of_decide_eq_true rfl⟩
                                  (.reject ⟨725, of_decide_eq_true rfl⟩)
                                  (.split ⟨34, of_decide_eq_true rfl⟩
                                    (.reject ⟨760, of_decide_eq_true rfl⟩)
                                    (.split ⟨22, of_decide_eq_true rfl⟩
                                      (.split ⟨23, of_decide_eq_true rfl⟩
                                        (.split ⟨31, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨46, of_decide_eq_true rfl⟩
                                        (.split ⟨47, of_decide_eq_true rfl⟩
                                        (.split ⟨27, of_decide_eq_true rfl⟩
                                        (.split ⟨2, of_decide_eq_true rfl⟩
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.split ⟨29, of_decide_eq_true rfl⟩
                                        (.split ⟨69, of_decide_eq_true rfl⟩
                                        (.split ⟨56, of_decide_eq_true rfl⟩
                                        (.split ⟨1, of_decide_eq_true rfl⟩
                                        (.split ⟨36, of_decide_eq_true rfl⟩
                                        (.split ⟨133, of_decide_eq_true rfl⟩
                                        (.split ⟨140, of_decide_eq_true rfl⟩
                                        (.split ⟨55, of_decide_eq_true rfl⟩
                                        (.split ⟨107, of_decide_eq_true rfl⟩
                                        (.split ⟨61, of_decide_eq_true rfl⟩
                                        (.split ⟨72, of_decide_eq_true rfl⟩
                                        (.split ⟨79, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨91, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨98, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.split ⟨104, of_decide_eq_true rfl⟩
                                        (.split ⟨120, of_decide_eq_true rfl⟩
                                        (.split ⟨123, of_decide_eq_true rfl⟩
                                        (.accept ⟨1419, of_decide_eq_true rfl⟩)
                                        (.reject ⟨657, of_decide_eq_true rfl⟩))
                                        (.reject ⟨639, of_decide_eq_true rfl⟩))
                                        (.reject ⟨546, of_decide_eq_true rfl⟩))
                                        (.reject ⟨541, of_decide_eq_true rfl⟩))
                                        (.reject ⟨28, of_decide_eq_true rfl⟩))
                                        (.reject ⟨532, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨473, of_decide_eq_true rfl⟩))
                                        (.reject ⟨468, of_decide_eq_true rfl⟩))
                                        (.reject ⟨393, of_decide_eq_true rfl⟩))
                                        (.reject ⟨356, of_decide_eq_true rfl⟩))
                                        (.reject ⟨341, of_decide_eq_true rfl⟩))
                                        (.reject ⟨334, of_decide_eq_true rfl⟩))
                                        (.reject ⟨310, of_decide_eq_true rfl⟩))
                                        (.reject ⟨264, of_decide_eq_true rfl⟩))
                                        (.reject ⟨263, of_decide_eq_true rfl⟩))
                                        (.reject ⟨242, of_decide_eq_true rfl⟩))
                                        (.reject ⟨237, of_decide_eq_true rfl⟩))
                                        (.reject ⟨317, of_decide_eq_true rfl⟩))
                                        (.reject ⟨266, of_decide_eq_true rfl⟩))
                                        (.reject ⟨151, of_decide_eq_true rfl⟩))
                                        (.reject ⟨37, of_decide_eq_true rfl⟩))
                                        (.reject ⟨0, of_decide_eq_true rfl⟩))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨284, of_decide_eq_true rfl⟩))
                                        (.reject ⟨276, of_decide_eq_true rfl⟩))
                                        (.reject ⟨198, of_decide_eq_true rfl⟩))
                                        (.reject ⟨191, of_decide_eq_true rfl⟩))
                                        (.reject ⟨157, of_decide_eq_true rfl⟩))
                                        (.reject ⟨108, of_decide_eq_true rfl⟩))
                                      (.split ⟨56, of_decide_eq_true rfl⟩
                                        (.reject ⟨23, of_decide_eq_true rfl⟩)
                                        (.split ⟨15, of_decide_eq_true rfl⟩
                                        (.reject ⟨31, of_decide_eq_true rfl⟩)
                                        (.split ⟨14, of_decide_eq_true rfl⟩
                                        (.reject ⟨56, of_decide_eq_true rfl⟩)
                                        (.split ⟨105, of_decide_eq_true rfl⟩
                                        (.reject ⟨71, of_decide_eq_true rfl⟩)
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.reject ⟨72, of_decide_eq_true rfl⟩)
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.reject ⟨75, of_decide_eq_true rfl⟩)
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.reject ⟨24, of_decide_eq_true rfl⟩)
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.reject ⟨66, of_decide_eq_true rfl⟩)
                                        (.split ⟨46, of_decide_eq_true rfl⟩
                                        (.reject ⟨80, of_decide_eq_true rfl⟩)
                                        (.split ⟨47, of_decide_eq_true rfl⟩
                                        (.reject ⟨81, of_decide_eq_true rfl⟩)
                                        (.split ⟨144, of_decide_eq_true rfl⟩
                                        (.reject ⟨88, of_decide_eq_true rfl⟩)
                                        (.split ⟨111, of_decide_eq_true rfl⟩
                                        (.reject ⟨166, of_decide_eq_true rfl⟩)
                                        (.split ⟨142, of_decide_eq_true rfl⟩
                                        (.reject ⟨170, of_decide_eq_true rfl⟩)
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.reject ⟨173, of_decide_eq_true rfl⟩)
                                        (.split ⟨16, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.reject ⟨175, of_decide_eq_true rfl⟩)
                                        (.split ⟨75, of_decide_eq_true rfl⟩
                                        (.reject ⟨176, of_decide_eq_true rfl⟩)
                                        (.split ⟨82, of_decide_eq_true rfl⟩
                                        (.reject ⟨177, of_decide_eq_true rfl⟩)
                                        (.split ⟨113, of_decide_eq_true rfl⟩
                                        (.reject ⟨178, of_decide_eq_true rfl⟩)
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.reject ⟨193, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.reject ⟨194, of_decide_eq_true rfl⟩)
                                        (.split ⟨32, of_decide_eq_true rfl⟩
                                        (.reject ⟨275, of_decide_eq_true rfl⟩)
                                        (.split ⟨31, of_decide_eq_true rfl⟩
                                        (.reject ⟨284, of_decide_eq_true rfl⟩)
                                        (.split ⟨55, of_decide_eq_true rfl⟩
                                        (.reject ⟨320, of_decide_eq_true rfl⟩)
                                        (.split ⟨36, of_decide_eq_true rfl⟩
                                        (.reject ⟨311, of_decide_eq_true rfl⟩)
                                        (.split ⟨133, of_decide_eq_true rfl⟩
                                        (.reject ⟨312, of_decide_eq_true rfl⟩)
                                        (.split ⟨91, of_decide_eq_true rfl⟩
                                        (.reject ⟨323, of_decide_eq_true rfl⟩)
                                        (.split ⟨18, of_decide_eq_true rfl⟩
                                        (.split ⟨35, of_decide_eq_true rfl⟩
                                        (.reject ⟨420, of_decide_eq_true rfl⟩)
                                        (.split ⟨48, of_decide_eq_true rfl⟩
                                        (.reject ⟨600, of_decide_eq_true rfl⟩)
                                        (.split ⟨44, of_decide_eq_true rfl⟩
                                        (.reject ⟨292, of_decide_eq_true rfl⟩)
                                        (.split ⟨53, of_decide_eq_true rfl⟩
                                        (.reject ⟨236, of_decide_eq_true rfl⟩)
                                        (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.reject ⟨634, of_decide_eq_true rfl⟩)
                                        (.split ⟨27, of_decide_eq_true rfl⟩
                                        (.split ⟨2, of_decide_eq_true rfl⟩
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.split ⟨29, of_decide_eq_true rfl⟩
                                        (.split ⟨69, of_decide_eq_true rfl⟩
                                        (.split ⟨61, of_decide_eq_true rfl⟩
                                        (.split ⟨79, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨72, of_decide_eq_true rfl⟩
                                        (.split ⟨98, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨104, of_decide_eq_true rfl⟩
                                        (.split ⟨120, of_decide_eq_true rfl⟩
                                        (.split ⟨123, of_decide_eq_true rfl⟩
                                        (.accept ⟨1420, of_decide_eq_true rfl⟩)
                                        (.reject ⟨657, of_decide_eq_true rfl⟩))
                                        (.reject ⟨639, of_decide_eq_true rfl⟩))
                                        (.reject ⟨546, of_decide_eq_true rfl⟩))
                                        (.reject ⟨28, of_decide_eq_true rfl⟩))
                                        (.reject ⟨532, of_decide_eq_true rfl⟩))
                                        (.reject ⟨358, of_decide_eq_true rfl⟩))
                                        (.reject ⟨389, of_decide_eq_true rfl⟩))
                                        (.reject ⟨393, of_decide_eq_true rfl⟩))
                                        (.reject ⟨341, of_decide_eq_true rfl⟩))
                                        (.reject ⟨266, of_decide_eq_true rfl⟩))
                                        (.reject ⟨151, of_decide_eq_true rfl⟩))
                                        (.reject ⟨37, of_decide_eq_true rfl⟩))
                                        (.reject ⟨0, of_decide_eq_true rfl⟩))
                                        (.split ⟨123, of_decide_eq_true rfl⟩
                                        (.reject ⟨65, of_decide_eq_true rfl⟩)
                                        (.split ⟨126, of_decide_eq_true rfl⟩
                                        (.reject ⟨121, of_decide_eq_true rfl⟩)
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.reject ⟨133, of_decide_eq_true rfl⟩)
                                        (.split ⟨98, of_decide_eq_true rfl⟩
                                        (.reject ⟨28, of_decide_eq_true rfl⟩)
                                        (.split ⟨79, of_decide_eq_true rfl⟩
                                        (.reject ⟨146, of_decide_eq_true rfl⟩)
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.reject ⟨300, of_decide_eq_true rfl⟩)
                                        (.split ⟨72, of_decide_eq_true rfl⟩
                                        (.reject ⟨381, of_decide_eq_true rfl⟩)
                                        (.split ⟨138, of_decide_eq_true rfl⟩
                                        (.reject ⟨360, of_decide_eq_true rfl⟩)
                                        (.split ⟨0, of_decide_eq_true rfl⟩
                                        (.reject ⟨670, of_decide_eq_true rfl⟩)
                                        (.split ⟨1, of_decide_eq_true rfl⟩
                                        (.reject ⟨671, of_decide_eq_true rfl⟩)
                                        (.split ⟨140, of_decide_eq_true rfl⟩
                                        (.reject ⟨370, of_decide_eq_true rfl⟩)
                                        (.split ⟨8, of_decide_eq_true rfl⟩
                                        (.reject ⟨673, of_decide_eq_true rfl⟩)
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.reject ⟨674, of_decide_eq_true rfl⟩)
                                        (.split ⟨54, of_decide_eq_true rfl⟩
                                        (.reject ⟨678, of_decide_eq_true rfl⟩)
                                        (.split ⟨57, of_decide_eq_true rfl⟩
                                        (.reject ⟨309, of_decide_eq_true rfl⟩)
                                        (.split ⟨58, of_decide_eq_true rfl⟩
                                        (.reject ⟨681, of_decide_eq_true rfl⟩)
                                        (.split ⟨131, of_decide_eq_true rfl⟩
                                        (.reject ⟨687, of_decide_eq_true rfl⟩)
                                        (.split ⟨132, of_decide_eq_true rfl⟩
                                        (.reject ⟨688, of_decide_eq_true rfl⟩)
                                        (.split ⟨137, of_decide_eq_true rfl⟩
                                        (.reject ⟨690, of_decide_eq_true rfl⟩)
                                        (.split ⟨42, of_decide_eq_true rfl⟩
                                        (.reject ⟨804, of_decide_eq_true rfl⟩)
                                        (.split ⟨107, of_decide_eq_true rfl⟩
                                        (.reject ⟨859, of_decide_eq_true rfl⟩)
                                        (.split ⟨69, of_decide_eq_true rfl⟩
                                        (.accept ⟨1465, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1466, of_decide_eq_true
                                          rfl⟩)))))))))))))))))))))))))))))
                                        (.reject ⟨411, of_decide_eq_true rfl⟩))))))))))))))
                                        (.reject ⟨60, of_decide_eq_true
                                          rfl⟩))))))))))))))))))))))))))))))))))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch457Checked : Certificate.checkMask projection candidates clauses
    103230680840817550979091221895506132602988112
    2361183241435091042336
    certificateBranch457 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch455 : Certificate 149 1467 991 :=
  .split ⟨6, of_decide_eq_true rfl⟩ certificateBranch456
    certificateBranch457

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch455Checked : Certificate.checkMask projection candidates clauses
    103230680840817550979091221895506132602988048
    2361183241435091042336
    certificateBranch455 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    103230680840817550979091221895506132602988048
    2361183241435091042336
    103230680840817550979091221895506132602988112
    2361183241435091042400
    ⟨6, of_decide_eq_true rfl⟩ certificateBranch456 certificateBranch457
    (by decide +kernel) certificateBranch456Checked certificateBranch457Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch453 : Certificate 149 1467 991 :=
  .split ⟨63, of_decide_eq_true rfl⟩ certificateBranch454
    certificateBranch455

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch453Checked : Certificate.checkMask projection candidates clauses
    103230680840817550979091212672134095748212240
    2361183241435091042336
    certificateBranch453 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    103230680840817550979091212672134095748212240
    2361183241435091042336
    103230680840817550979091221895506132602988048
    2370406613471945818144
    ⟨63, of_decide_eq_true rfl⟩ certificateBranch454 certificateBranch455
    (by decide +kernel) certificateBranch454Checked certificateBranch455Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch451 : Certificate 149 1467 991 :=
  .split ⟨129, of_decide_eq_true rfl⟩ certificateBranch452
    certificateBranch453

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch451Checked : Certificate.checkMask projection candidates clauses
    103230000276083709102164285922919232211789328
    2361183241435091042336
    certificateBranch451 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    103230000276083709102164285922919232211789328
    2361183241435091042336
    103230680840817550979091212672134095748212240
    680564733841876929287932456298627465248
    ⟨129, of_decide_eq_true rfl⟩ certificateBranch452 certificateBranch453
    (by decide +kernel) certificateBranch452Checked certificateBranch453Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch449 : Certificate 149 1467 991 :=
  .split ⟨141, of_decide_eq_true rfl⟩ certificateBranch450
    certificateBranch451

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch449Checked : Certificate.checkMask projection candidates clauses
    100442407126267381209472321138838187023541776
    2361183241435091042336
    certificateBranch449 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100442407126267381209472321138838187023541776
    2361183241435091042336
    103230000276083709102164285922919232211789328
    2787593149816327892694325967322480279289888
    ⟨141, of_decide_eq_true rfl⟩ certificateBranch450 certificateBranch451
    (by decide +kernel) certificateBranch450Checked certificateBranch451Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch447 : Certificate 149 1467 991 :=
  .split ⟨65, of_decide_eq_true rfl⟩ certificateBranch448
    certificateBranch449

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch447Checked : Certificate.checkMask projection candidates clauses
    100442407126267381209472284245350039604438544
    2361183241435091042336
    certificateBranch447 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100442407126267381209472284245350039604438544
    2361183241435091042336
    100442407126267381209472321138838187023541776
    2398076729582510145568
    ⟨65, of_decide_eq_true rfl⟩ certificateBranch448 certificateBranch449
    (by decide +kernel) certificateBranch448Checked certificateBranch449Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch445 : Certificate 149 1467 991 :=
  .split ⟨127, of_decide_eq_true rfl⟩ certificateBranch446
    certificateBranch447

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch445Checked : Certificate.checkMask projection candidates clauses
    100442236985083920740240552558046323720332816
    2361183241435091042336
    certificateBranch445 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100442236985083920740240552558046323720332816
    2361183241435091042336
    100442407126267381209472284245350039604438544
    170141183460469234092870545150975148064
    ⟨127, of_decide_eq_true rfl⟩ certificateBranch446 certificateBranch447
    (by decide +kernel) certificateBranch446Checked certificateBranch447Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch443 : Certificate 149 1467 991 :=
  .split ⟨128, of_decide_eq_true rfl⟩ certificateBranch444
    certificateBranch445

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch443Checked : Certificate.checkMask projection candidates clauses
    100441896702716999801777089183438891952121360
    2361183241435091042336
    certificateBranch443 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441896702716999801777089183438891952121360
    2361183241435091042336
    100442236985083920740240552558046323720332816
    340282366920938465824557848866859253792
    ⟨128, of_decide_eq_true rfl⟩ certificateBranch444 certificateBranch445
    (by decide +kernel) certificateBranch444Checked certificateBranch445Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch441 : Certificate 149 1467 991 :=
  .split ⟨88, of_decide_eq_true rfl⟩ certificateBranch442
    certificateBranch443

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch441Checked : Certificate.checkMask projection candidates clauses
    100441896702716999492292079362093823227340304
    2361183241435091042336
    certificateBranch441 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441896702716999492292079362093823227340304
    2361183241435091042336
    100441896702716999801777089183438891952121360
    309487371004586503815823392
    ⟨88, of_decide_eq_true rfl⟩ certificateBranch442 certificateBranch443
    (by decide +kernel) certificateBranch442Checked certificateBranch443Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch439 : Certificate 149 1467 991 :=
  .split ⟨112, of_decide_eq_true rfl⟩ certificateBranch440
    certificateBranch441

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch439Checked : Certificate.checkMask projection candidates clauses
    100441896697524702633757251733563326898120208
    2361183241435091042336
    certificateBranch439 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441896697524702633757251733563326898120208
    2361183241435091042336
    100441896702716999492292079362093823227340304
    5192296858537188811771931420262432
    ⟨112, of_decide_eq_true rfl⟩ certificateBranch440 certificateBranch441
    (by decide +kernel) certificateBranch440Checked certificateBranch441Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch458 : Certificate 149 1467 991 :=
  (.reject ⟨306, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch458Checked : Certificate.checkMask projection candidates clauses
    100441896697524702633759612916804761720727056
    268435488
    certificateBranch458 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch438 : Certificate 149 1467 991 :=
  .split ⟨71, of_decide_eq_true rfl⟩ certificateBranch439
    certificateBranch458

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch438Checked : Certificate.checkMask projection candidates clauses
    100441896697524702633757251733563326898120208
    268435488
    certificateBranch438 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441896697524702633757251733563326898120208
    268435488
    100441896697524702633759612916804761720727056
    2361183241435091042336
    ⟨71, of_decide_eq_true rfl⟩ certificateBranch439 certificateBranch458
    (by decide +kernel) certificateBranch439Checked certificateBranch458Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch436 : Certificate 149 1467 991 :=
  .split ⟨26, of_decide_eq_true rfl⟩ certificateBranch437
    certificateBranch438

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch436Checked : Certificate.checkMask projection candidates clauses
    100441896697524702633757251733563326831011344
    268435488
    certificateBranch436 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441896697524702633757251733563326831011344
    268435488
    100441896697524702633757251733563326898120208
    335544352
    ⟨26, of_decide_eq_true rfl⟩ certificateBranch437 certificateBranch438
    (by decide +kernel) certificateBranch437Checked certificateBranch438Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch434 : Certificate 149 1467 991 :=
  .split ⟨102, of_decide_eq_true rfl⟩ certificateBranch435
    certificateBranch436

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch434Checked : Certificate.checkMask projection candidates clauses
    100441896697519632031356338815957340018189840
    268435488
    certificateBranch434 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441896697519632031356338815957340018189840
    268435488
    100441896697524702633757251733563326831011344
    5070602400912917605987081256992
    ⟨102, of_decide_eq_true rfl⟩ certificateBranch435 certificateBranch436
    (by decide +kernel) certificateBranch435Checked certificateBranch436Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch432 : Certificate 149 1467 991 :=
  .split ⟨89, of_decide_eq_true rfl⟩ certificateBranch433
    certificateBranch434

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch432Checked : Certificate.checkMask projection candidates clauses
    100441896697519631412386319173267202568627728
    268435488
    certificateBranch432 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441896697519631412386319173267202568627728
    268435488
    100441896697519632031356338815957340018189840
    618970019642690137717997600
    ⟨89, of_decide_eq_true rfl⟩ certificateBranch433 certificateBranch434
    (by decide +kernel) certificateBranch433Checked certificateBranch434Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch430 : Certificate 149 1467 991 :=
  .split ⟨125, of_decide_eq_true rfl⟩ certificateBranch431
    certificateBranch432

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch430Checked : Certificate.checkMask projection candidates clauses
    100441854162223766295078386251441273597601296
    268435488
    certificateBranch430 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441854162223766295078386251441273597601296
    268435488
    100441896697519631412386319173267202568627728
    42535295865117307932921825929239461920
    ⟨125, of_decide_eq_true rfl⟩ certificateBranch431 certificateBranch432
    (by decide +kernel) certificateBranch431Checked certificateBranch432Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch428 : Certificate 149 1467 991 :=
  .split ⟨106, of_decide_eq_true rfl⟩ certificateBranch429
    certificateBranch430

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch428Checked : Certificate.checkMask projection candidates clauses
    100441854162142636656663779569745484592457232
    268435488
    certificateBranch428 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441854162142636656663779569745484592457232
    268435488
    100441854162223766295078386251441273597601296
    81129638414606681695789273579552
    ⟨106, of_decide_eq_true rfl⟩ certificateBranch429 certificateBranch430
    (by decide +kernel) certificateBranch429Checked certificateBranch430Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch426 : Certificate 149 1467 991 :=
  .split ⟨74, of_decide_eq_true rfl⟩ certificateBranch427
    certificateBranch428

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch426Checked : Certificate.checkMask projection candidates clauses
    100441854162142636656644890103814006011602448
    268435488
    certificateBranch426 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441854162142636656644890103814006011602448
    268435488
    100441854162142636656663779569745484592457232
    18889465931478849290272
    ⟨74, of_decide_eq_true rfl⟩ certificateBranch427 certificateBranch428
    (by decide +kernel) certificateBranch427Checked certificateBranch428Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch424 : Certificate 149 1467 991 :=
  .split ⟨99, of_decide_eq_true rfl⟩ certificateBranch425
    certificateBranch426

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch424Checked : Certificate.checkMask projection candidates clauses
    100441854162142002831344775989113257659999760
    268435488
    certificateBranch424 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441854162142002831344775989113257659999760
    268435488
    100441854162142636656644890103814006011602448
    633825300114114700748620038176
    ⟨99, of_decide_eq_true rfl⟩ certificateBranch425 certificateBranch426
    (by decide +kernel) certificateBranch425Checked certificateBranch426Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch422 : Certificate 149 1467 991 :=
  .split ⟨97, of_decide_eq_true rfl⟩ certificateBranch423
    certificateBranch424

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch422Checked : Certificate.checkMask projection candidates clauses
    100441854162141844375019747460438070572099088
    268435488
    certificateBranch422 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441854162141844375019747460438070572099088
    268435488
    100441854162142002831344775989113257659999760
    158456325028528675187356336160
    ⟨97, of_decide_eq_true rfl⟩ certificateBranch423 certificateBranch424
    (by decide +kernel) certificateBranch423Checked certificateBranch424Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch420 : Certificate 149 1467 991 :=
  .split ⟨30, of_decide_eq_true rfl⟩ certificateBranch421
    certificateBranch422

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch420Checked : Certificate.checkMask projection candidates clauses
    100441854162141844375019747460438069498357264
    268435488
    certificateBranch420 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441854162141844375019747460438069498357264
    268435488
    100441854162141844375019747460438070572099088
    1342177312
    ⟨30, of_decide_eq_true rfl⟩ certificateBranch421 certificateBranch422
    (by decide +kernel) certificateBranch421Checked certificateBranch422Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch418 : Certificate 149 1467 991 :=
  .split ⟨114, of_decide_eq_true rfl⟩ certificateBranch419
    certificateBranch420

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch418Checked : Certificate.checkMask projection candidates clauses
    100441854141372656940880436946316084181476880
    268435488
    certificateBranch418 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441854141372656940880436946316084181476880
    268435488
    100441854162141844375019747460438069498357264
    20769187434139310514121985585315872
    ⟨114, of_decide_eq_true rfl⟩ certificateBranch419 certificateBranch420
    (by decide +kernel) certificateBranch419Checked certificateBranch420Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch416 : Certificate 149 1467 991 :=
  .split ⟨62, of_decide_eq_true rfl⟩ certificateBranch417
    certificateBranch418

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch416Checked : Certificate.checkMask projection candidates clauses
    100441854141372656940880432334630065754088976
    268435488
    certificateBranch416 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441854141372656940880432334630065754088976
    268435488
    100441854141372656940880436946316084181476880
    4611686018695823392
    ⟨62, of_decide_eq_true rfl⟩ certificateBranch417 certificateBranch418
    (by decide +kernel) certificateBranch417Checked certificateBranch418Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch414 : Certificate 149 1467 991 :=
  .split ⟨20, of_decide_eq_true rfl⟩ certificateBranch415
    certificateBranch416

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch414Checked : Certificate.checkMask projection candidates clauses
    100441854141372656940880432334630065753040400
    268435488
    certificateBranch414 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441854141372656940880432334630065753040400
    268435488
    100441854141372656940880432334630065754088976
    269484064
    ⟨20, of_decide_eq_true rfl⟩ certificateBranch415 certificateBranch416
    (by decide +kernel) certificateBranch415Checked certificateBranch416Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch412 : Certificate 149 1467 991 :=
  .split ⟨13, of_decide_eq_true rfl⟩ certificateBranch413
    certificateBranch414

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch412Checked : Certificate.checkMask projection candidates clauses
    100441854141372656940880432334630065753032208
    268435488
    certificateBranch412 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441854141372656940880432334630065753032208
    268435488
    100441854141372656940880432334630065753040400
    268443680
    ⟨13, of_decide_eq_true rfl⟩ certificateBranch413 certificateBranch414
    (by decide +kernel) certificateBranch413Checked certificateBranch414Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch410 : Certificate 149 1467 991 :=
  .split ⟨85, of_decide_eq_true rfl⟩ certificateBranch411
    certificateBranch412

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch410Checked : Certificate.checkMask projection candidates clauses
    100441854141372656902194806106961932162434576
    268435488
    certificateBranch410 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441854141372656902194806106961932162434576
    268435488
    100441854141372656940880432334630065753032208
    38685626227668133859033120
    ⟨85, of_decide_eq_true rfl⟩ certificateBranch411 certificateBranch412
    (by decide +kernel) certificateBranch411Checked certificateBranch412Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch408 : Certificate 149 1467 991 :=
  .split ⟨60, of_decide_eq_true rfl⟩ certificateBranch409
    certificateBranch410

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch408Checked : Certificate.checkMask projection candidates clauses
    100441854141372656902194804954040427555587600
    268435488
    certificateBranch408 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441854141372656902194804954040427555587600
    268435488
    100441854141372656902194806106961932162434576
    1152921504875282464
    ⟨60, of_decide_eq_true rfl⟩ certificateBranch409 certificateBranch410
    (by decide +kernel) certificateBranch409Checked certificateBranch410Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch406 : Certificate 149 1467 991 :=
  .split ⟨9, of_decide_eq_true rfl⟩ certificateBranch407
    certificateBranch408

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch406Checked : Certificate.checkMask projection candidates clauses
    100441854141372656902194804954040427555587088
    268435488
    certificateBranch406 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441854141372656902194804954040427555587088
    268435488
    100441854141372656902194804954040427555587600
    268436000
    ⟨9, of_decide_eq_true rfl⟩ certificateBranch407 certificateBranch408
    (by decide +kernel) certificateBranch407Checked certificateBranch408Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch404 : Certificate 149 1467 991 :=
  .split ⟨4, of_decide_eq_true rfl⟩ certificateBranch405
    certificateBranch406

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch404Checked : Certificate.checkMask projection candidates clauses
    100441854141372656902194804954040427555587072
    268435488
    certificateBranch404 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100441854141372656902194804954040427555587072
    268435488
    100441854141372656902194804954040427555587088
    268435504
    ⟨4, of_decide_eq_true rfl⟩ certificateBranch405 certificateBranch406
    (by decide +kernel) certificateBranch405Checked certificateBranch406Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch402 : Certificate 149 1467 991 :=
  .split ⟨136, of_decide_eq_true rfl⟩ certificateBranch403
    certificateBranch404

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch402Checked : Certificate.checkMask projection candidates clauses
    100354741855440896655548181054537894893454336
    268435488
    certificateBranch402 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100354741855440896655548181054537894893454336
    268435488
    100441854141372656902194804954040427555587072
    87112285931760246646623899502532930568224
    ⟨136, of_decide_eq_true rfl⟩ certificateBranch403 certificateBranch404
    (by decide +kernel) certificateBranch403Checked certificateBranch404Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch400 : Certificate 149 1467 991 :=
  .split ⟨116, of_decide_eq_true rfl⟩ certificateBranch401
    certificateBranch402

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch400Checked : Certificate.checkMask projection candidates clauses
    100354741772364146918990938998049953625932800
    268435488
    certificateBranch400 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100354741772364146918990938998049953625932800
    268435488
    100354741855440896655548181054537894893454336
    83076749736557242056487941535957024
    ⟨116, of_decide_eq_true rfl⟩ certificateBranch401 certificateBranch402
    (by decide +kernel) certificateBranch401Checked certificateBranch402Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch398 : Certificate 149 1467 991 :=
  .split ⟨130, of_decide_eq_true rfl⟩ certificateBranch399
    certificateBranch400

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch398Checked : Certificate.checkMask projection candidates clauses
    100353380642896463165137085499620226553086976
    268435488
    certificateBranch398 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100353380642896463165137085499620226553086976
    268435488
    100354741772364146918990938998049953625932800
    1361129467683753853853498429727341281312
    ⟨130, of_decide_eq_true rfl⟩ certificateBranch399 certificateBranch400
    (by decide +kernel) certificateBranch399Checked certificateBranch400Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch396 : Certificate 149 1467 991 :=
  .split ⟨103, of_decide_eq_true rfl⟩ certificateBranch397
    certificateBranch398

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch396Checked : Certificate.checkMask projection candidates clauses
    100353380642886321960335259664408252927443968
    268435488
    certificateBranch396 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100353380642886321960335259664408252927443968
    268435488
    100353380642896463165137085499620226553086976
    10141204801825835211973894078496
    ⟨103, of_decide_eq_true rfl⟩ certificateBranch397 certificateBranch398
    (by decide +kernel) certificateBranch397Checked certificateBranch398Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch459 : Certificate 149 1467 991 :=
  (.reject ⟨148, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch459Checked : Certificate.checkMask projection candidates clauses
    100353380642886321960335259664408253195879424
    32
    certificateBranch459 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch395 : Certificate 149 1467 991 :=
  .split ⟨28, of_decide_eq_true rfl⟩ certificateBranch396
    certificateBranch459

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch395Checked : Certificate.checkMask projection candidates clauses
    100353380642886321960335259664408252927443968
    32
    certificateBranch395 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100353380642886321960335259664408252927443968
    32
    100353380642886321960335259664408253195879424
    268435488
    ⟨28, of_decide_eq_true rfl⟩ certificateBranch396 certificateBranch459
    (by decide +kernel) certificateBranch396Checked certificateBranch459Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch393 : Certificate 149 1467 991 :=
  .split ⟨25, of_decide_eq_true rfl⟩ certificateBranch394
    certificateBranch395

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch393Checked : Certificate.checkMask projection candidates clauses
    100353380642886321960335259664408252893889536
    32
    certificateBranch393 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100353380642886321960335259664408252893889536
    32
    100353380642886321960335259664408252927443968
    33554464
    ⟨25, of_decide_eq_true rfl⟩ certificateBranch394 certificateBranch395
    (by decide +kernel) certificateBranch394Checked certificateBranch395Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch391 : Certificate 149 1467 991 :=
  .split ⟨92, of_decide_eq_true rfl⟩ certificateBranch392
    certificateBranch393

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch391Checked : Certificate.checkMask projection candidates clauses
    100353380642886317008575102522887153297392640
    32
    certificateBranch391 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100353380642886317008575102522887153297392640
    32
    100353380642886321960335259664408252893889536
    4951760157141521099596496928
    ⟨92, of_decide_eq_true rfl⟩ certificateBranch392 certificateBranch393
    (by decide +kernel) certificateBranch392Checked certificateBranch393Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch389 : Certificate 149 1467 991 :=
  .split ⟨40, of_decide_eq_true rfl⟩ certificateBranch390
    certificateBranch391

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch389Checked : Certificate.checkMask projection candidates clauses
    100353380642886317008575102522886053785764864
    32
    certificateBranch389 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100353380642886317008575102522886053785764864
    32
    100353380642886317008575102522887153297392640
    1099511627808
    ⟨40, of_decide_eq_true rfl⟩ certificateBranch390 certificateBranch391
    (by decide +kernel) certificateBranch390Checked certificateBranch391Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch387 : Certificate 149 1467 991 :=
  .split ⟨41, of_decide_eq_true rfl⟩ certificateBranch388
    certificateBranch389

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch387Checked : Certificate.checkMask projection candidates clauses
    100353380642886317008575102522883854762509312
    32
    certificateBranch387 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    100353380642886317008575102522883854762509312
    32
    100353380642886317008575102522886053785764864
    2199023255584
    ⟨41, of_decide_eq_true rfl⟩ certificateBranch388 certificateBranch389
    (by decide +kernel) certificateBranch388Checked certificateBranch389Checked

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
