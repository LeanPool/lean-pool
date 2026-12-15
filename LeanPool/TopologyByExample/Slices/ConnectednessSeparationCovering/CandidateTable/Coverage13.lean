/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateTable.Coverage12

/-! # Coverage certificate for the topology profiles -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch245 : Certificate 149 1467 991 :=
  .split ⟨99, of_decide_eq_true rfl⟩ certificateBranch246
    certificateBranch259

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch245Checked : Certificate.checkMask projection candidates clauses
    546368598144829113368066002107176073614589952
    3639107320865032988991922280209534356291584
    certificateBranch245 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368598144829113368066002107176073614589952
    3639107320865032988991922280209534356291584
    546368598144829747193366116221876821966192640
    3639107320865666814292036394910282707894272
    ⟨99, of_decide_eq_true rfl⟩ certificateBranch246 certificateBranch259
    (by decide +kernel) certificateBranch246Checked certificateBranch259Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch260 : Certificate 149 1467 991 :=
  (.reject ⟨543, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch260Checked : Certificate.checkMask projection candidates clauses
    546368598144834183970466915024782060427411456
    3639107320859962386591009362603547543470080
    certificateBranch260 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch244 : Certificate 149 1467 991 :=
  .split ⟨102, of_decide_eq_true rfl⟩ certificateBranch245
    certificateBranch260

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch244Checked : Certificate.checkMask projection candidates clauses
    546368598144829113368066002107176073614589952
    3639107320859962386591009362603547543470080
    certificateBranch244 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368598144829113368066002107176073614589952
    3639107320859962386591009362603547543470080
    546368598144834183970466915024782060427411456
    3639107320865032988991922280209534356291584
    ⟨102, of_decide_eq_true rfl⟩ certificateBranch245 certificateBranch260
    (by decide +kernel) certificateBranch245Checked certificateBranch260Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch261 : Certificate 149 1467 991 :=
  (.reject ⟨407, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch261Checked : Certificate.checkMask projection candidates clauses
    546368598144829113368670465016983388201943040
    3639107320859962385986546452796232956116992
    certificateBranch261 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch243 : Certificate 149 1467 991 :=
  .split ⟨79, of_decide_eq_true rfl⟩ certificateBranch244
    certificateBranch261

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch243Checked : Certificate.checkMask projection candidates clauses
    546368598144829113368066002107176073614589952
    3639107320859962385986546452796232956116992
    certificateBranch243 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368598144829113368066002107176073614589952
    3639107320859962385986546452796232956116992
    546368598144829113368670465016983388201943040
    3639107320859962386591009362603547543470080
    ⟨79, of_decide_eq_true rfl⟩ certificateBranch244 certificateBranch261
    (by decide +kernel) certificateBranch244Checked certificateBranch261Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch262 : Certificate 149 1467 991 :=
  (.reject ⟨119, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch262Checked : Certificate.checkMask projection candidates clauses
    546368598144829113368066002107176073681698816
    3639107320859962385986546452796232889008128
    certificateBranch262 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch242 : Certificate 149 1467 991 :=
  .split ⟨26, of_decide_eq_true rfl⟩ certificateBranch243
    certificateBranch262

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch242Checked : Certificate.checkMask projection candidates clauses
    546368598144829113368066002107176073614589952
    3639107320859962385986546452796232889008128
    certificateBranch242 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368598144829113368066002107176073614589952
    3639107320859962385986546452796232889008128
    546368598144829113368066002107176073681698816
    3639107320859962385986546452796232956116992
    ⟨26, of_decide_eq_true rfl⟩ certificateBranch243 certificateBranch262
    (by decide +kernel) certificateBranch243Checked certificateBranch262Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert293 : Certificate 149 1467 991 :=
  .split ⟨67, of_decide_eq_true rfl⟩ certificateBranch241
    certificateBranch242

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert293Checked : Certificate.checkMask projection candidates clauses
    546368598144829113368065854533223483938177024
    3639107320859962385986546452796232889008128
    cert293 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368598144829113368065854533223483938177024
    3639107320859962385986546452796232889008128
    546368598144829113368066002107176073614589952
    3639107320859962385986694026748822565421056
    ⟨67, of_decide_eq_true rfl⟩ certificateBranch241 certificateBranch242
    (by decide +kernel) certificateBranch241Checked certificateBranch242Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert275 : Certificate 149 1467 991 :=
  .split ⟨128, of_decide_eq_true rfl⟩ cert276
    cert293

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert275Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    3639107320859962385986546452796232889008128
    cert275 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    3639107320859962385986546452796232889008128
    546368598144829113368065854533223483938177024
    3639447603226883324450009827403664657219584
    ⟨128, of_decide_eq_true rfl⟩ cert276 cert293
    (by decide +kernel) cert276Checked cert293Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert294 : Certificate 149 1467 991 :=
  (.reject ⟨415, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert294Checked : Certificate.checkMask projection candidates clauses
    546368257862462192430811316978230681344671744
    3639107320859962384777620633181603714301952
    cert294 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert274 : Certificate 149 1467 991 :=
  .split ⟨80, of_decide_eq_true rfl⟩ cert275
    cert294

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert274Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    3639107320859962384777620633181603714301952
    cert274 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    3639107320859962384777620633181603714301952
    546368257862462192430811316978230681344671744
    3639107320859962385986546452796232889008128
    ⟨80, of_decide_eq_true rfl⟩ cert275 cert294
    (by decide +kernel) cert275Checked cert294Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert295 : Certificate 149 1467 991 :=
  (.reject ⟨747, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert295Checked : Certificate.checkMask projection candidates clauses
    547065156149916274402775382354636313467027456
    2942209033405880411604629437161342417240064
    cert295 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert273 : Certificate 149 1467 991 :=
  .split ⟨139, of_decide_eq_true rfl⟩ cert274
    cert295

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert273Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    2942209033405880411604629437161342417240064
    cert273 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    2942209033405880411604629437161342417240064
    547065156149916274402775382354636313467027456
    3639107320859962384777620633181603714301952
    ⟨139, of_decide_eq_true rfl⟩ cert274 cert295
    (by decide +kernel) cert274Checked cert295Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert296 : Certificate 149 1467 991 :=
  (.reject ⟨620, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert296Checked : Certificate.checkMask projection candidates clauses
    546368257945538942166159633215103993437487104
    2942208950329130675047387380673401149718528
    cert296 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert272 : Certificate 149 1467 991 :=
  .split ⟨116, of_decide_eq_true rfl⟩ cert273
    cert296

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert272Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    2942208950329130675047387380673401149718528
    cert272 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    2942208950329130675047387380673401149718528
    546368257945538942166159633215103993437487104
    2942209033405880411604629437161342417240064
    ⟨116, of_decide_eq_true rfl⟩ cert273 cert296
    (by decide +kernel) cert273Checked cert296Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert297 : Certificate 149 1467 991 :=
  (.reject ⟨728, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert297Checked : Certificate.checkMask projection candidates clauses
    546411814005428072552925703108367318501031936
    2898652807363250551724075430922134818652160
    cert297 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert271 : Certificate 149 1467 991 :=
  .split ⟨135, of_decide_eq_true rfl⟩ cert272
    cert297

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert271Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    2898652807363250551724075430922134818652160
    cert271 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    2898652807363250551724075430922134818652160
    546411814005428072552925703108367318501031936
    2942208950329130675047387380673401149718528
    ⟨135, of_decide_eq_true rfl⟩ cert272 cert297
    (by decide +kernel) cert272Checked cert297Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert298 : Certificate 149 1467 991 :=
  (.reject ⟨84, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert298Checked : Certificate.checkMask projection candidates clauses
    546368257862464727730802847617419045576376320
    2898652807360715250523618972119141412241408
    cert298 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert270 : Certificate 149 1467 991 :=
  .split ⟨101, of_decide_eq_true rfl⟩ cert271
    cert298

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert270Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    2898652807360715250523618972119141412241408
    cert270 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    2898652807360715250523618972119141412241408
    546368257862464727730802847617419045576376320
    2898652807363250551724075430922134818652160
    ⟨101, of_decide_eq_true rfl⟩ cert271 cert298
    (by decide +kernel) cert271Checked cert298Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert299 : Certificate 149 1467 991 :=
  (.reject ⟨726, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert299Checked : Certificate.checkMask projection candidates clauses
    546390035933945132491264047133491685335498752
    2876874735877775188861962997243508246708224
    cert299 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert269 : Certificate 149 1467 991 :=
  .split ⟨134, of_decide_eq_true rfl⟩ cert270
    cert299

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert269Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    2876874735877775188861962997243508246708224
    cert269 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    2876874735877775188861962997243508246708224
    546390035933945132491264047133491685335498752
    2898652807360715250523618972119141412241408
    ⟨134, of_decide_eq_true rfl⟩ cert270 cert299
    (by decide +kernel) cert270Checked cert299Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert300 : Certificate 149 1467 991 :=
  (.reject ⟨346, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert300Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602400381988089024741376
    2876874735877775188861953773871471391932416
    cert300 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert268 : Certificate 149 1467 991 :=
  .split ⟨63, of_decide_eq_true rfl⟩ cert269
    cert300

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert268Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    2876874735877775188861953773871471391932416
    cert268 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    2876874735877775188861953773871471391932416
    546368257862462192429602400381988089024741376
    2876874735877775188861962997243508246708224
    ⟨63, of_decide_eq_true rfl⟩ cert269 cert300
    (by decide +kernel) cert269Checked cert300Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert301 : Certificate 149 1467 991 :=
  (.split ⟨4, of_decide_eq_true rfl⟩
    (.split ⟨6, of_decide_eq_true rfl⟩
      (.split ⟨56, of_decide_eq_true rfl⟩
        (.split ⟨96, of_decide_eq_true rfl⟩
          (.split ⟨43, of_decide_eq_true rfl⟩
            (.reject ⟨708, of_decide_eq_true rfl⟩)
            (.split ⟨128, of_decide_eq_true rfl⟩
              (.reject ⟨235, of_decide_eq_true rfl⟩)
              (.split ⟨67, of_decide_eq_true rfl⟩
                (.reject ⟨86, of_decide_eq_true rfl⟩)
                (.split ⟨26, of_decide_eq_true rfl⟩
                  (.split ⟨79, of_decide_eq_true rfl⟩
                    (.split ⟨106, of_decide_eq_true rfl⟩
                      (.split ⟨3, of_decide_eq_true rfl⟩
                        (.split ⟨102, of_decide_eq_true rfl⟩
                          (.reject ⟨709, of_decide_eq_true rfl⟩)
                          (.split ⟨92, of_decide_eq_true rfl⟩
                            (.split ⟨25, of_decide_eq_true rfl⟩
                              (.split ⟨5, of_decide_eq_true rfl⟩
                                (.split ⟨64, of_decide_eq_true rfl⟩
                                  (.split ⟨63, of_decide_eq_true rfl⟩
                                    (.split ⟨72, of_decide_eq_true rfl⟩
                                      (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨127, of_decide_eq_true rfl⟩
                                        (.reject ⟨710, of_decide_eq_true rfl⟩)
                                        (.split ⟨13, of_decide_eq_true rfl⟩
                                        (.split ⟨9, of_decide_eq_true rfl⟩
                                        (.split ⟨109, of_decide_eq_true rfl⟩
                                        (.split ⟨138, of_decide_eq_true rfl⟩
                                        (.split ⟨146, of_decide_eq_true rfl⟩
                                        (.split ⟨108, of_decide_eq_true rfl⟩
                                        (.split ⟨52, of_decide_eq_true rfl⟩
                                        (.split ⟨27, of_decide_eq_true rfl⟩
                                        (.split ⟨2, of_decide_eq_true rfl⟩
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.split ⟨29, of_decide_eq_true rfl⟩
                                        (.split ⟨69, of_decide_eq_true rfl⟩
                                        (.split ⟨61, of_decide_eq_true rfl⟩
                                        (.split ⟨98, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨104, of_decide_eq_true rfl⟩
                                        (.split ⟨120, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨123, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨134, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨823, of_decide_eq_true rfl⟩)
                                        (.accept ⟨839, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.reject ⟨185, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨827, of_decide_eq_true rfl⟩)
                                        (.accept ⟨843, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨847, of_decide_eq_true rfl⟩)
                                        (.accept ⟨851, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.reject ⟨185, of_decide_eq_true rfl⟩))
                                        (.reject ⟨729, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨84, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨68, of_decide_eq_true rfl⟩
                                        (.reject ⟨723, of_decide_eq_true rfl⟩)
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.reject ⟨725, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.reject ⟨542, of_decide_eq_true rfl⟩)
                                        (.accept ⟨831, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.reject ⟨450, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨384, of_decide_eq_true rfl⟩))
                                        (.reject ⟨659, of_decide_eq_true rfl⟩))
                                        (.reject ⟨654, of_decide_eq_true rfl⟩))
                                        (.reject ⟨639, of_decide_eq_true rfl⟩))
                                        (.reject ⟨546, of_decide_eq_true rfl⟩))
                                        (.reject ⟨28, of_decide_eq_true rfl⟩))
                                        (.reject ⟨532, of_decide_eq_true rfl⟩))
                                        (.reject ⟨341, of_decide_eq_true rfl⟩))
                                        (.reject ⟨266, of_decide_eq_true rfl⟩))
                                        (.reject ⟨151, of_decide_eq_true rfl⟩))
                                        (.reject ⟨37, of_decide_eq_true rfl⟩))
                                        (.reject ⟨0, of_decide_eq_true rfl⟩))
                                        (.split ⟨70, of_decide_eq_true rfl⟩
                                        (.split ⟨134, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨98, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨29, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨120, of_decide_eq_true rfl⟩
                                        (.split ⟨69, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨124, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.split ⟨123, of_decide_eq_true rfl⟩
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨855, of_decide_eq_true rfl⟩)
                                        (.accept ⟨887, of_decide_eq_true rfl⟩))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨384, of_decide_eq_true rfl⟩))
                                        (.reject ⟨131, of_decide_eq_true rfl⟩))
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.reject ⟨660, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨863, of_decide_eq_true rfl⟩)
                                        (.accept ⟨895, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨705, of_decide_eq_true rfl⟩))
                                        (.reject ⟨655, of_decide_eq_true rfl⟩))
                                        (.reject ⟨647, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.reject ⟨185, of_decide_eq_true rfl⟩))
                                        (.split ⟨123, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.accept ⟨859, of_decide_eq_true rfl⟩)
                                        (.accept ⟨871, of_decide_eq_true rfl⟩))
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.accept ⟨891, of_decide_eq_true rfl⟩)
                                        (.reject ⟨39, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨384, of_decide_eq_true rfl⟩))
                                        (.reject ⟨131, of_decide_eq_true rfl⟩))
                                        (.reject ⟨123, of_decide_eq_true rfl⟩))
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.reject ⟨660, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.accept ⟨867, of_decide_eq_true rfl⟩)
                                        (.accept ⟨875, of_decide_eq_true rfl⟩))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨510, of_decide_eq_true rfl⟩))
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.accept ⟨899, of_decide_eq_true rfl⟩)
                                        (.accept ⟨902, of_decide_eq_true rfl⟩))))))
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.reject ⟨266, of_decide_eq_true rfl⟩)
                                        (.split ⟨68, of_decide_eq_true rfl⟩
                                        (.reject ⟨267, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨77, of_decide_eq_true rfl⟩
                                        (.split ⟨12, of_decide_eq_true rfl⟩
                                        (.split ⟨95, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨124, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.reject ⟨705, of_decide_eq_true rfl⟩)
                                        (.split ⟨140, of_decide_eq_true rfl⟩
                                        (.split ⟨123, of_decide_eq_true rfl⟩
                                        (.accept ⟨879, of_decide_eq_true rfl⟩)
                                        (.accept ⟨883, of_decide_eq_true rfl⟩))
                                        (.reject ⟨749, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨653, of_decide_eq_true rfl⟩))
                                        (.reject ⟨646, of_decide_eq_true rfl⟩))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨510, of_decide_eq_true rfl⟩))
                                        (.reject ⟨508, of_decide_eq_true rfl⟩))
                                        (.reject ⟨51, of_decide_eq_true rfl⟩))
                                        (.reject ⟨373, of_decide_eq_true rfl⟩))
                                        (.reject ⟨268, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨642, of_decide_eq_true rfl⟩))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨153, of_decide_eq_true rfl⟩))
                                        (.reject ⟨138, of_decide_eq_true rfl⟩))
                                        (.reject ⟨28, of_decide_eq_true rfl⟩))
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.split ⟨69, of_decide_eq_true rfl⟩
                                        (.split ⟨123, of_decide_eq_true rfl⟩
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨906, of_decide_eq_true rfl⟩)
                                        (.accept ⟨914, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨938, of_decide_eq_true rfl⟩)
                                        (.accept ⟨946, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨922, of_decide_eq_true rfl⟩)
                                        (.accept ⟨930, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨954, of_decide_eq_true rfl⟩)
                                        (.accept ⟨962, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨384, of_decide_eq_true rfl⟩))
                                        (.reject ⟨131, of_decide_eq_true rfl⟩))
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.reject ⟨660, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.accept ⟨910, of_decide_eq_true rfl⟩)
                                        (.accept ⟨942, of_decide_eq_true rfl⟩))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨510, of_decide_eq_true rfl⟩))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨918, of_decide_eq_true rfl⟩)
                                        (.accept ⟨926, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨950, of_decide_eq_true rfl⟩)
                                        (.accept ⟨958, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.reject ⟨439, of_decide_eq_true rfl⟩)
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.accept ⟨934, of_decide_eq_true rfl⟩)
                                        (.accept ⟨966, of_decide_eq_true rfl⟩))
                                        (.reject ⟨440, of_decide_eq_true rfl⟩)))))))
                                        (.reject ⟨266, of_decide_eq_true rfl⟩))
                                        (.reject ⟨705, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.reject ⟨185, of_decide_eq_true rfl⟩))
                                        (.reject ⟨730, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨84, of_decide_eq_true rfl⟩))
                                        (.reject ⟨144, of_decide_eq_true rfl⟩))
                                        (.reject ⟨142, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨307, of_decide_eq_true rfl⟩))
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.reject ⟨85, of_decide_eq_true rfl⟩)
                                        (.split ⟨77, of_decide_eq_true rfl⟩
                                        (.split ⟨12, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨10, of_decide_eq_true rfl⟩
                                        (.reject ⟨575, of_decide_eq_true rfl⟩)
                                        (.split ⟨110, of_decide_eq_true rfl⟩
                                        (.reject ⟨34, of_decide_eq_true rfl⟩)
                                        (.split ⟨70, of_decide_eq_true rfl⟩
                                        (.reject ⟨584, of_decide_eq_true rfl⟩)
                                        (.split ⟨27, of_decide_eq_true rfl⟩
                                        (.split ⟨2, of_decide_eq_true rfl⟩
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.split ⟨29, of_decide_eq_true rfl⟩
                                        (.split ⟨69, of_decide_eq_true rfl⟩
                                        (.split ⟨61, of_decide_eq_true rfl⟩
                                        (.split ⟨93, of_decide_eq_true rfl⟩
                                        (.split ⟨98, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨104, of_decide_eq_true rfl⟩
                                        (.split ⟨134, of_decide_eq_true rfl⟩
                                        (.reject ⟨588, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨107, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨617, of_decide_eq_true rfl⟩)
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨120, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨123, of_decide_eq_true rfl⟩
                                        (.split ⟨68, of_decide_eq_true rfl⟩
                                        (.reject ⟨723, of_decide_eq_true rfl⟩)
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.reject ⟨725, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.reject ⟨542, of_decide_eq_true rfl⟩)
                                        (.accept ⟨835, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨659, of_decide_eq_true rfl⟩))
                                        (.reject ⟨653, of_decide_eq_true rfl⟩))
                                        (.reject ⟨639, of_decide_eq_true rfl⟩))
                                        (.reject ⟨619, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨589, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.reject ⟨450, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨546, of_decide_eq_true rfl⟩))
                                        (.reject ⟨386, of_decide_eq_true rfl⟩))
                                        (.reject ⟨532, of_decide_eq_true rfl⟩))
                                        (.reject ⟨352, of_decide_eq_true rfl⟩))
                                        (.reject ⟨341, of_decide_eq_true rfl⟩))
                                        (.reject ⟨266, of_decide_eq_true rfl⟩))
                                        (.reject ⟨151, of_decide_eq_true rfl⟩))
                                        (.reject ⟨37, of_decide_eq_true rfl⟩))
                                        (.reject ⟨0, of_decide_eq_true rfl⟩))
                                        (.reject ⟨142, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨441, of_decide_eq_true rfl⟩))
                                        (.reject ⟨51, of_decide_eq_true rfl⟩))
                                        (.reject ⟨379, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨30, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨759, of_decide_eq_true rfl⟩))
                                        (.reject ⟨741, of_decide_eq_true rfl⟩))
                                        (.reject ⟨697, of_decide_eq_true rfl⟩))
                                        (.reject ⟨32, of_decide_eq_true rfl⟩))
                                        (.reject ⟨695, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨536, of_decide_eq_true rfl⟩))
                                      (.reject ⟨357, of_decide_eq_true rfl⟩))
                                    (.reject ⟨345, of_decide_eq_true rfl⟩))
                                  (.reject ⟨348, of_decide_eq_true rfl⟩))
                                (.reject ⟨17, of_decide_eq_true rfl⟩))
                              (.reject ⟨115, of_decide_eq_true rfl⟩))
                            (.reject ⟨495, of_decide_eq_true rfl⟩)))
                        (.reject ⟨698, of_decide_eq_true rfl⟩))
                      (.reject ⟨565, of_decide_eq_true rfl⟩))
                    (.reject ⟨407, of_decide_eq_true rfl⟩))
                  (.reject ⟨119, of_decide_eq_true rfl⟩)))))
          (.reject ⟨513, of_decide_eq_true rfl⟩))
        (.reject ⟨315, of_decide_eq_true rfl⟩))
      (.reject ⟨27, of_decide_eq_true rfl⟩))
    (.reject ⟨15, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert301Checked : Certificate.checkMask projection candidates clauses
    546368938427196034306529317907830915706388480
    2876194171143933311935027024656607855509504
    cert301 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert267 : Certificate 149 1467 991 :=
  .split ⟨129, of_decide_eq_true rfl⟩ cert268
    cert301

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert267Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    2876194171143933311935027024656607855509504
    cert267 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    2876194171143933311935027024656607855509504
    546368938427196034306529317907830915706388480
    2876874735877775188861953773871471391932416
    ⟨129, of_decide_eq_true rfl⟩ cert268 cert301
    (by decide +kernel) cert268Checked cert301Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert302 : Certificate 149 1467 991 :=
  (.reject ⟨350, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert302Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602428052104199589068800
    2876194171143933311934990131168460436406272
    cert302 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert266 : Certificate 149 1467 991 :=
  .split ⟨65, of_decide_eq_true rfl⟩ cert267
    cert302

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert266Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    2876194171143933311934990131168460436406272
    cert266 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    2876194171143933311934990131168460436406272
    546368257862462192429602428052104199589068800
    2876194171143933311935027024656607855509504
    ⟨65, of_decide_eq_true rfl⟩ cert267 cert302
    (by decide +kernel) cert267Checked cert302Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert303 : Certificate 149 1467 991 :=
  (.reject ⟨750, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert303Checked : Certificate.checkMask projection candidates clauses
    549155851012278520322294355942697097358213120
    88601021327605419243025347087415248158720
    cert303 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert265 : Certificate 149 1467 991 :=
  .split ⟨141, of_decide_eq_true rfl⟩ cert266
    cert303

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert265Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    88601021327605419243025347087415248158720
    cert265 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    88601021327605419243025347087415248158720
    549155851012278520322294355942697097358213120
    2876194171143933311934990131168460436406272
    ⟨141, of_decide_eq_true rfl⟩ cert266 cert303
    (by decide +kernel) cert266Checked cert303Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert304 : Certificate 149 1467 991 :=
  (.reject ⟨732, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert304Checked : Certificate.checkMask projection candidates clauses
    546455370148393952676249015058118584832098304
    1488735395845172596401447584882586025984
    cert304 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert264 : Certificate 149 1467 991 :=
  .split ⟨136, of_decide_eq_true rfl⟩ cert265
    cert304

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert264Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    1488735395845172596401447584882586025984
    cert264 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    1488735395845172596401447584882586025984
    546455370148393952676249015058118584832098304
    88601021327605419243025347087415248158720
    ⟨136, of_decide_eq_true rfl⟩ cert265 cert304
    (by decide +kernel) cert265Checked cert304Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert305 : Certificate 149 1467 991 :=
  (.reject ⟨663, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert305Checked : Certificate.checkMask projection candidates clauses
    546368300397758057546910324080441981140992000
    1446200099980055288468525758953614999552
    cert305 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert263 : Certificate 149 1467 991 :=
  .split ⟨125, of_decide_eq_true rfl⟩ cert264
    cert305

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert263Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200099980055288468525758953614999552
    cert263 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200099980055288468525758953614999552
    546368300397758057546910324080441981140992000
    1488735395845172596401447584882586025984
    ⟨125, of_decide_eq_true rfl⟩ cert264 cert305
    (by decide +kernel) cert264Checked cert305Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert306 : Certificate 149 1467 991 :=
  (.reject ⟨550, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert306Checked : Certificate.checkMask projection candidates clauses
    546368257862502757248809694499463946672537600
    1446200059415236081165184911059112427520
    cert306 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert262 : Certificate 149 1467 991 :=
  .split ⟨105, of_decide_eq_true rfl⟩ cert263
    cert306

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert262Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200059415236081165184911059112427520
    cert262 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200059415236081165184911059112427520
    546368257862502757248809694499463946672537600
    1446200099980055288468525758953614999552
    ⟨105, of_decide_eq_true rfl⟩ cert263 cert306
    (by decide +kernel) cert263Checked cert306Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert307 : Certificate 149 1467 991 :=
  (.reject ⟨109, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert307Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052178354176
    1446200059415236081165184911059104038912
    cert307 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert261 : Certificate 149 1467 991 :=
  .split ⟨23, of_decide_eq_true rfl⟩ cert262
    cert307

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert261Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200059415236081165184911059104038912
    cert261 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200059415236081165184911059104038912
    546368257862462192429602391158616052178354176
    1446200059415236081165184911059112427520
    ⟨23, of_decide_eq_true rfl⟩ cert262 cert307
    (by decide +kernel) cert262Checked cert307Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert308 : Certificate 149 1467 991 :=
  (.reject ⟨69, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert308Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158897527146676224
    1446200059415236081165184629584127328256
    cert308 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert260 : Certificate 149 1467 991 :=
  .split ⟨48, of_decide_eq_true rfl⟩ cert261
    cert308

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert260Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200059415236081165184629584127328256
    cert260 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200059415236081165184629584127328256
    546368257862462192429602391158897527146676224
    1446200059415236081165184911059104038912
    ⟨48, of_decide_eq_true rfl⟩ cert261 cert308
    (by decide +kernel) cert261Checked cert308Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert309 : Certificate 149 1467 991 :=
  (.reject ⟨436, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert309Checked : Certificate.checkMask projection candidates clauses
    546368257862462192439273797715533085567614976
    1446200059415226409758627712550729678848
    cert309 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert259 : Certificate 149 1467 991 :=
  .split ⟨83, of_decide_eq_true rfl⟩ cert260
    cert309

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert259Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200059415226409758627712550729678848
    cert259 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    1446200059415226409758627712550729678848
    546368257862462192439273797715533085567614976
    1446200059415236081165184629584127328256
    ⟨83, of_decide_eq_true rfl⟩ cert260 cert309
    (by decide +kernel) cert260Checked cert309Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert310 : Certificate 149 1467 991 :=
  (.reject ⟨284, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert310Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158756789658320896
    1446200059415226409758627571813241323520
    cert310 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
