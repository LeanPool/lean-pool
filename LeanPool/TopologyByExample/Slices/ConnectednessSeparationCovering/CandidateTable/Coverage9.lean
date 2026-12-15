/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateTable.Coverage8

/-! # Coverage certificate for the topology profiles -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch190 : Certificate 149 1467 991 :=
  .split ⟨97, of_decide_eq_true rfl⟩ certificateBranch191
    certificateBranch206

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch190Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829607660983949675942643355361840
    certificateBranch190 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829607660983949675942643355361840
    583306421380553165710985801336212038777044992
    89660405366829766117308978204617830443262512
    ⟨97, of_decide_eq_true rfl⟩ certificateBranch191 certificateBranch206
    (by decide +kernel) certificateBranch191Checked certificateBranch206Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch207 : Certificate 149 1467 991 :=
  (.reject ⟨112, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch207Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851705921536
    89660405366829607660983949675942643338584624
    certificateBranch207 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch189 : Certificate 149 1467 991 :=
  .split ⟨24, of_decide_eq_true rfl⟩ certificateBranch190
    certificateBranch207

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch189Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829607660983949675942643338584624
    certificateBranch189 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829607660983949675942643338584624
    583306421380553007254660772807536851705921536
    89660405366829607660983949675942643355361840
    ⟨24, of_decide_eq_true rfl⟩ certificateBranch190 certificateBranch207
    (by decide +kernel) certificateBranch190Checked certificateBranch207Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch208 : Certificate 149 1467 991 :=
  (.reject ⟨461, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch208Checked : Certificate.checkMask projection candidates clauses
    583306421380553008492600812092917126588268544
    89660405366829606423043910390562368439460400
    certificateBranch208 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch188 : Certificate 149 1467 991 :=
  .split ⟨90, of_decide_eq_true rfl⟩ certificateBranch189
    certificateBranch208

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch188Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829606423043910390562368439460400
    certificateBranch188 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829606423043910390562368439460400
    583306421380553008492600812092917126588268544
    89660405366829607660983949675942643338584624
    ⟨90, of_decide_eq_true rfl⟩ certificateBranch189 certificateBranch208
    (by decide +kernel) certificateBranch189Checked certificateBranch208Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch209 : Certificate 149 1467 991 :=
  (.reject ⟨128, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch209Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807818326665854976
    89660405366829606423043910390280893462749744
    certificateBranch209 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch187 : Certificate 149 1467 991 :=
  .split ⟨48, of_decide_eq_true rfl⟩ certificateBranch188
    certificateBranch209

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch187Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829606423043910390280893462749744
    certificateBranch187 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829606423043910390280893462749744
    583306421380553007254660772807818326665854976
    89660405366829606423043910390562368439460400
    ⟨48, of_decide_eq_true rfl⟩ certificateBranch188 certificateBranch209
    (by decide +kernel) certificateBranch188Checked certificateBranch209Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch210 : Certificate 149 1467 991 :=
  (.reject ⟨434, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch210Checked : Certificate.checkMask projection candidates clauses
    583306421380553007264332179364453885086793728
    89660405366829606413372503833363860065100336
    certificateBranch210 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch186 : Certificate 149 1467 991 :=
  .split ⟨83, of_decide_eq_true rfl⟩ certificateBranch187
    certificateBranch210

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch186Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829606413372503833363860065100336
    certificateBranch186 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829606413372503833363860065100336
    583306421380553007264332179364453885086793728
    89660405366829606423043910390280893462749744
    ⟨83, of_decide_eq_true rfl⟩ certificateBranch187 certificateBranch210
    (by decide +kernel) certificateBranch187Checked certificateBranch210Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch211 : Certificate 149 1467 991 :=
  (.reject ⟨175, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch211Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807537126567051264
    89660405366829606413372503833363585187193392
    certificateBranch211 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch185 : Certificate 149 1467 991 :=
  .split ⟨38, of_decide_eq_true rfl⟩ certificateBranch186
    certificateBranch211

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch185Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829606413372503833363585187193392
    certificateBranch185 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829606413372503833363585187193392
    583306421380553007254660772807537126567051264
    89660405366829606413372503833363860065100336
    ⟨38, of_decide_eq_true rfl⟩ certificateBranch186 certificateBranch211
    (by decide +kernel) certificateBranch186Checked certificateBranch211Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch212 : Certificate 149 1467 991 :=
  (.reject ⟨363, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch212Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254670217540502590979571712
    89660405366829606413363059100397845896766000
    certificateBranch212 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch184 : Certificate 149 1467 991 :=
  .split ⟨73, of_decide_eq_true rfl⟩ certificateBranch185
    certificateBranch212

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch184Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829606413363059100397845896766000
    certificateBranch184 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829606413363059100397845896766000
    583306421380553007254670217540502590979571712
    89660405366829606413372503833363585187193392
    ⟨73, of_decide_eq_true rfl⟩ certificateBranch185 certificateBranch212
    (by decide +kernel) certificateBranch185Checked certificateBranch212Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch213 : Certificate 149 1467 991 :=
  (.reject ⟨367, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch213Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254679662273468330269999104
    89660405366829606413344169634466367315911216
    certificateBranch213 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch183 : Certificate 149 1467 991 :=
  .split ⟨74, of_decide_eq_true rfl⟩ certificateBranch184
    certificateBranch213

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch183Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829606413344169634466367315911216
    certificateBranch183 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829606413344169634466367315911216
    583306421380553007254679662273468330269999104
    89660405366829606413363059100397845896766000
    ⟨74, of_decide_eq_true rfl⟩ certificateBranch184 certificateBranch213
    (by decide +kernel) certificateBranch184Checked certificateBranch213Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch214 : Certificate 149 1467 991 :=
  (.reject ⟨345, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch214Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660782030908888543920128
    89660405366829606413344160411094330461135408
    certificateBranch214 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch182 : Certificate 149 1467 991 :=
  .split ⟨63, of_decide_eq_true rfl⟩ certificateBranch183
    certificateBranch214

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch182Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829606413344160411094330461135408
    certificateBranch182 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829606413344160411094330461135408
    583306421380553007254660782030908888543920128
    89660405366829606413344169634466367315911216
    ⟨63, of_decide_eq_true rfl⟩ certificateBranch183 certificateBranch214
    (by decide +kernel) certificateBranch183Checked certificateBranch214Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch215 : Certificate 149 1467 991 :=
  (.reject ⟨348, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch215Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660791254280925398695936
    89660405366829606413344141964350256751583792
    certificateBranch215 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch181 : Certificate 149 1467 991 :=
  .split ⟨64, of_decide_eq_true rfl⟩ certificateBranch182
    certificateBranch215

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch181Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829606413344141964350256751583792
    certificateBranch181 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829606413344141964350256751583792
    583306421380553007254660791254280925398695936
    89660405366829606413344160411094330461135408
    ⟨64, of_decide_eq_true rfl⟩ certificateBranch182 certificateBranch215
    (by decide +kernel) certificateBranch182Checked certificateBranch215Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch216 : Certificate 149 1467 991 :=
  (.reject ⟨115, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch216Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851722698752
    89660405366829606413344141964350256718029360
    certificateBranch216 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert187 : Certificate 149 1467 991 :=
  .split ⟨25, of_decide_eq_true rfl⟩ certificateBranch181
    certificateBranch216

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert187Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829606413344141964350256718029360
    cert187 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829606413344141964350256718029360
    583306421380553007254660772807536851722698752
    89660405366829606413344141964350256751583792
    ⟨25, of_decide_eq_true rfl⟩ certificateBranch181 certificateBranch216
    (by decide +kernel) certificateBranch181Checked certificateBranch216Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert189 : Certificate 149 1467 991 :=
  (.reject ⟨495, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert189Checked : Certificate.checkMask projection candidates clauses
    583306421380553012206420929949057951285641216
    89660405366829601461583984822829157188641328
    cert189 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert191 : Certificate 149 1467 991 :=
  (.reject ⟨119, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert191Checked : Certificate.checkMask projection candidates clauses
    583306421380553012206420929949057951352750080
    89660405366829601461584021716317304540635696
    cert191 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch222 : Certificate 149 1467 991 :=
  (.split ⟨24, of_decide_eq_true rfl⟩
    (.split ⟨119, of_decide_eq_true rfl⟩
      (.split ⟨111, of_decide_eq_true rfl⟩
        (.split ⟨98, of_decide_eq_true rfl⟩
          (.split ⟨7, of_decide_eq_true rfl⟩
            (.split ⟨29, of_decide_eq_true rfl⟩
              (.split ⟨120, of_decide_eq_true rfl⟩
                (.split ⟨135, of_decide_eq_true rfl⟩
                  (.split ⟨11, of_decide_eq_true rfl⟩
                    (.split ⟨69, of_decide_eq_true rfl⟩
                      (.split ⟨101, of_decide_eq_true rfl⟩
                        (.split ⟨116, of_decide_eq_true rfl⟩
                          (.split ⟨6, of_decide_eq_true rfl⟩
                            (.split ⟨71, of_decide_eq_true rfl⟩
                              (.reject ⟨497, of_decide_eq_true rfl⟩)
                              (.split ⟨51, of_decide_eq_true rfl⟩
                                (.split ⟨124, of_decide_eq_true rfl⟩
                                  (.split ⟨122, of_decide_eq_true rfl⟩
                                    (.split ⟨97, of_decide_eq_true rfl⟩
                                      (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨82, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨63, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨1267, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1339, of_decide_eq_true rfl⟩))
                                        (.reject ⟨494, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨345, of_decide_eq_true rfl⟩))
                                        (.reject ⟨347, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨490, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨1268, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1340, of_decide_eq_true rfl⟩))))
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨536, of_decide_eq_true rfl⟩)
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨537, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1421, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨622, of_decide_eq_true rfl⟩))
                                        (.reject ⟨556, of_decide_eq_true rfl⟩))
                                        (.reject ⟨363, of_decide_eq_true rfl⟩))
                                        (.reject ⟨366, of_decide_eq_true rfl⟩))
                                      (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨347, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.split ⟨63, of_decide_eq_true rfl⟩
                                        (.reject ⟨349, of_decide_eq_true rfl⟩)
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.reject ⟨525, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨1269, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1341, of_decide_eq_true rfl⟩))
                                        (.reject ⟨552, of_decide_eq_true rfl⟩))
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨536, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1422, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨541, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨191, of_decide_eq_true rfl⟩))))
                                    (.reject ⟨655, of_decide_eq_true rfl⟩))
                                  (.reject ⟨647, of_decide_eq_true rfl⟩))
                                (.reject ⟨306, of_decide_eq_true rfl⟩)))
                            (.reject ⟨26, of_decide_eq_true rfl⟩))
                          (.reject ⟨620, of_decide_eq_true rfl⟩))
                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                      (.reject ⟨266, of_decide_eq_true rfl⟩))
                    (.reject ⟨47, of_decide_eq_true rfl⟩))
                  (.split ⟨97, of_decide_eq_true rfl⟩
                    (.split ⟨74, of_decide_eq_true rfl⟩
                      (.split ⟨73, of_decide_eq_true rfl⟩
                        (.split ⟨82, of_decide_eq_true rfl⟩
                          (.split ⟨117, of_decide_eq_true rfl⟩
                            (.split ⟨118, of_decide_eq_true rfl⟩
                              (.split ⟨69, of_decide_eq_true rfl⟩
                                (.split ⟨99, of_decide_eq_true rfl⟩
                                  (.split ⟨40, of_decide_eq_true rfl⟩
                                    (.split ⟨41, of_decide_eq_true rfl⟩
                                      (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨63, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨1271, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1343, of_decide_eq_true rfl⟩))
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.reject ⟨46, of_decide_eq_true rfl⟩)
                                        (.split ⟨93, of_decide_eq_true rfl⟩
                                        (.reject ⟨143, of_decide_eq_true rfl⟩)
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨30, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨1275, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1347, of_decide_eq_true rfl⟩))
                                        (.reject ⟨649, of_decide_eq_true rfl⟩))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨566, of_decide_eq_true rfl⟩))
                                        (.reject ⟨445, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨494, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨345, of_decide_eq_true rfl⟩))
                                        (.reject ⟨347, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                      (.reject ⟨199, of_decide_eq_true rfl⟩))
                                    (.split ⟨41, of_decide_eq_true rfl⟩
                                      (.reject ⟨490, of_decide_eq_true rfl⟩)
                                      (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨1272, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1344, of_decide_eq_true rfl⟩))
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.reject ⟨46, of_decide_eq_true rfl⟩)
                                        (.split ⟨93, of_decide_eq_true rfl⟩
                                        (.reject ⟨143, of_decide_eq_true rfl⟩)
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨30, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨1276, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1348, of_decide_eq_true rfl⟩))
                                        (.reject ⟨649, of_decide_eq_true rfl⟩))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨566, of_decide_eq_true rfl⟩))
                                        (.reject ⟨445, of_decide_eq_true rfl⟩)))))))
                                  (.split ⟨25, of_decide_eq_true rfl⟩
                                    (.reject ⟨536, of_decide_eq_true rfl⟩)
                                    (.split ⟨28, of_decide_eq_true rfl⟩
                                      (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨537, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.accept ⟨1427, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1433, of_decide_eq_true rfl⟩))))
                                      (.reject ⟨148, of_decide_eq_true rfl⟩))))
                                (.split ⟨11, of_decide_eq_true rfl⟩
                                  (.reject ⟨266, of_decide_eq_true rfl⟩)
                                  (.split ⟨101, of_decide_eq_true rfl⟩
                                    (.reject ⟨46, of_decide_eq_true rfl⟩)
                                    (.split ⟨93, of_decide_eq_true rfl⟩
                                      (.reject ⟨143, of_decide_eq_true rfl⟩)
                                      (.split ⟨68, of_decide_eq_true rfl⟩
                                        (.reject ⟨267, of_decide_eq_true rfl⟩)
                                        (.split ⟨77, of_decide_eq_true rfl⟩
                                        (.split ⟨12, of_decide_eq_true rfl⟩
                                        (.split ⟨3, of_decide_eq_true rfl⟩
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨95, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨124, of_decide_eq_true rfl⟩
                                        (.split ⟨30, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨140, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨63, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨1278, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1350, of_decide_eq_true rfl⟩))
                                        (.reject ⟨494, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨537, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨345, of_decide_eq_true rfl⟩))
                                        (.reject ⟨347, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨490, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1279, of_decide_eq_true rfl⟩)
                                        (.reject ⟨536, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1351, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1437, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨749, of_decide_eq_true rfl⟩))
                                        (.reject ⟨653, of_decide_eq_true rfl⟩))
                                        (.reject ⟨649, of_decide_eq_true rfl⟩))
                                        (.reject ⟨646, of_decide_eq_true rfl⟩))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨566, of_decide_eq_true rfl⟩))
                                        (.reject ⟨508, of_decide_eq_true rfl⟩))
                                        (.reject ⟨445, of_decide_eq_true rfl⟩))
                                        (.reject ⟨8, of_decide_eq_true rfl⟩))
                                        (.reject ⟨51, of_decide_eq_true rfl⟩))
                                        (.reject ⟨373, of_decide_eq_true rfl⟩)))))))
                              (.reject ⟨635, of_decide_eq_true rfl⟩))
                            (.reject ⟨622, of_decide_eq_true rfl⟩))
                          (.reject ⟨556, of_decide_eq_true rfl⟩))
                        (.reject ⟨363, of_decide_eq_true rfl⟩))
                      (.reject ⟨366, of_decide_eq_true rfl⟩))
                    (.split ⟨64, of_decide_eq_true rfl⟩
                      (.reject ⟨493, of_decide_eq_true rfl⟩)
                      (.split ⟨39, of_decide_eq_true rfl⟩
                        (.split ⟨41, of_decide_eq_true rfl⟩
                          (.reject ⟨347, of_decide_eq_true rfl⟩)
                          (.split ⟨40, of_decide_eq_true rfl⟩
                            (.reject ⟨199, of_decide_eq_true rfl⟩)
                            (.split ⟨63, of_decide_eq_true rfl⟩
                              (.reject ⟨349, of_decide_eq_true rfl⟩)
                              (.split ⟨94, of_decide_eq_true rfl⟩
                                (.split ⟨89, of_decide_eq_true rfl⟩
                                  (.reject ⟨525, of_decide_eq_true rfl⟩)
                                  (.split ⟨100, of_decide_eq_true rfl⟩
                                    (.split ⟨115, of_decide_eq_true rfl⟩
                                      (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨69, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨1273, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1345, of_decide_eq_true rfl⟩))
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.reject ⟨46, of_decide_eq_true rfl⟩)
                                        (.split ⟨93, of_decide_eq_true rfl⟩
                                        (.reject ⟨143, of_decide_eq_true rfl⟩)
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.split ⟨30, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨1277, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1349, of_decide_eq_true rfl⟩))
                                        (.reject ⟨649, of_decide_eq_true rfl⟩))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨624, of_decide_eq_true rfl⟩))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨566, of_decide_eq_true rfl⟩))
                                        (.reject ⟨445, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨552, of_decide_eq_true rfl⟩))
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨536, of_decide_eq_true rfl⟩)
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.accept ⟨1428, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1434, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.reject ⟨266, of_decide_eq_true rfl⟩)
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.reject ⟨46, of_decide_eq_true rfl⟩)
                                        (.split ⟨93, of_decide_eq_true rfl⟩
                                        (.reject ⟨143, of_decide_eq_true rfl⟩)
                                        (.split ⟨68, of_decide_eq_true rfl⟩
                                        (.reject ⟨267, of_decide_eq_true rfl⟩)
                                        (.split ⟨77, of_decide_eq_true rfl⟩
                                        (.split ⟨12, of_decide_eq_true rfl⟩
                                        (.split ⟨3, of_decide_eq_true rfl⟩
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨95, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.split ⟨124, of_decide_eq_true rfl⟩
                                        (.split ⟨30, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨140, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1280, of_decide_eq_true rfl⟩)
                                        (.reject ⟨536, of_decide_eq_true rfl⟩))
                                        (.reject ⟨363, of_decide_eq_true rfl⟩))
                                        (.reject ⟨367, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1352, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1438, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨749, of_decide_eq_true rfl⟩))
                                        (.reject ⟨653, of_decide_eq_true rfl⟩))
                                        (.reject ⟨649, of_decide_eq_true rfl⟩))
                                        (.reject ⟨646, of_decide_eq_true rfl⟩))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨624, of_decide_eq_true rfl⟩))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨566, of_decide_eq_true rfl⟩))
                                        (.reject ⟨508, of_decide_eq_true rfl⟩))
                                        (.reject ⟨445, of_decide_eq_true rfl⟩))
                                        (.reject ⟨8, of_decide_eq_true rfl⟩))
                                        (.reject ⟨51, of_decide_eq_true rfl⟩))
                                        (.reject ⟨373, of_decide_eq_true rfl⟩)))))))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                      (.reject ⟨616, of_decide_eq_true rfl⟩))
                                    (.reject ⟨541, of_decide_eq_true rfl⟩)))
                                (.reject ⟨506, of_decide_eq_true rfl⟩)))))
                        (.reject ⟨191, of_decide_eq_true rfl⟩)))))
                (.reject ⟨642, of_decide_eq_true rfl⟩))
              (.reject ⟨153, of_decide_eq_true rfl⟩))
            (.reject ⟨28, of_decide_eq_true rfl⟩))
          (.split ⟨11, of_decide_eq_true rfl⟩
            (.split ⟨69, of_decide_eq_true rfl⟩
              (.split ⟨7, of_decide_eq_true rfl⟩
                (.reject ⟨354, of_decide_eq_true rfl⟩)
                (.split ⟨135, of_decide_eq_true rfl⟩
                  (.split ⟨101, of_decide_eq_true rfl⟩
                    (.split ⟨116, of_decide_eq_true rfl⟩
                      (.split ⟨6, of_decide_eq_true rfl⟩
                        (.split ⟨71, of_decide_eq_true rfl⟩
                          (.reject ⟨497, of_decide_eq_true rfl⟩)
                          (.split ⟨51, of_decide_eq_true rfl⟩
                            (.split ⟨97, of_decide_eq_true rfl⟩
                              (.split ⟨74, of_decide_eq_true rfl⟩
                                (.split ⟨73, of_decide_eq_true rfl⟩
                                  (.split ⟨82, of_decide_eq_true rfl⟩
                                    (.split ⟨117, of_decide_eq_true rfl⟩
                                      (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨63, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨1289, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1361, of_decide_eq_true rfl⟩))
                                        (.reject ⟨494, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨345, of_decide_eq_true rfl⟩))
                                        (.reject ⟨347, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨490, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨1290, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1362, of_decide_eq_true rfl⟩))))
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨536, of_decide_eq_true rfl⟩)
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨537, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1449, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                      (.reject ⟨622, of_decide_eq_true rfl⟩))
                                    (.reject ⟨556, of_decide_eq_true rfl⟩))
                                  (.reject ⟨363, of_decide_eq_true rfl⟩))
                                (.reject ⟨366, of_decide_eq_true rfl⟩))
                              (.split ⟨64, of_decide_eq_true rfl⟩
                                (.reject ⟨493, of_decide_eq_true rfl⟩)
                                (.split ⟨39, of_decide_eq_true rfl⟩
                                  (.split ⟨41, of_decide_eq_true rfl⟩
                                    (.reject ⟨347, of_decide_eq_true rfl⟩)
                                    (.split ⟨40, of_decide_eq_true rfl⟩
                                      (.reject ⟨199, of_decide_eq_true rfl⟩)
                                      (.split ⟨63, of_decide_eq_true rfl⟩
                                        (.reject ⟨349, of_decide_eq_true rfl⟩)
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.reject ⟨525, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨1291, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1363, of_decide_eq_true rfl⟩))
                                        (.reject ⟨552, of_decide_eq_true rfl⟩))
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨536, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1450, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨541, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩)))))
                                  (.reject ⟨191, of_decide_eq_true rfl⟩))))
                            (.reject ⟨306, of_decide_eq_true rfl⟩)))
                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                      (.reject ⟨620, of_decide_eq_true rfl⟩))
                    (.reject ⟨542, of_decide_eq_true rfl⟩))
                  (.reject ⟨730, of_decide_eq_true rfl⟩)))
              (.reject ⟨266, of_decide_eq_true rfl⟩))
            (.reject ⟨44, of_decide_eq_true rfl⟩)))
        (.reject ⟨563, of_decide_eq_true rfl⟩))
      (.reject ⟨562, of_decide_eq_true rfl⟩))
    (.reject ⟨112, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch222Checked : Certificate.checkMask projection candidates clauses
    583306421380553012206420966842546098771853312
    89660416000653569239978984375711963901207088
    certificateBranch222 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch223 : Certificate 149 1467 991 :=
  (.split ⟨60, of_decide_eq_true rfl⟩
    (.reject ⟨460, of_decide_eq_true rfl⟩)
    (.split ⟨62, of_decide_eq_true rfl⟩
      (.reject ⟨335, of_decide_eq_true rfl⟩)
      (.split ⟨103, of_decide_eq_true rfl⟩
        (.reject ⟨343, of_decide_eq_true rfl⟩)
        (.split ⟨114, of_decide_eq_true rfl⟩
          (.reject ⟨344, of_decide_eq_true rfl⟩)
          (.split ⟨74, of_decide_eq_true rfl⟩
            (.reject ⟨461, of_decide_eq_true rfl⟩)
            (.split ⟨97, of_decide_eq_true rfl⟩
              (.reject ⟨366, of_decide_eq_true rfl⟩)
              (.split ⟨25, of_decide_eq_true rfl⟩
                (.reject ⟨367, of_decide_eq_true rfl⟩)
                (.split ⟨28, of_decide_eq_true rfl⟩
                  (.split ⟨99, of_decide_eq_true rfl⟩
                    (.reject ⟨463, of_decide_eq_true rfl⟩)
                    (.split ⟨119, of_decide_eq_true rfl⟩
                      (.reject ⟨465, of_decide_eq_true rfl⟩)
                      (.split ⟨125, of_decide_eq_true rfl⟩
                        (.reject ⟨466, of_decide_eq_true rfl⟩)
                        (.split ⟨115, of_decide_eq_true rfl⟩
                          (.split ⟨64, of_decide_eq_true rfl⟩
                            (.reject ⟨493, of_decide_eq_true rfl⟩)
                            (.split ⟨39, of_decide_eq_true rfl⟩
                              (.split ⟨41, of_decide_eq_true rfl⟩
                                (.reject ⟨347, of_decide_eq_true rfl⟩)
                                (.split ⟨40, of_decide_eq_true rfl⟩
                                  (.reject ⟨199, of_decide_eq_true rfl⟩)
                                  (.split ⟨63, of_decide_eq_true rfl⟩
                                    (.reject ⟨349, of_decide_eq_true rfl⟩)
                                    (.split ⟨94, of_decide_eq_true rfl⟩
                                      (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.reject ⟨525, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.split ⟨37, of_decide_eq_true rfl⟩
                                        (.reject ⟨614, of_decide_eq_true rfl⟩)
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨98, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨29, of_decide_eq_true rfl⟩
                                        (.split ⟨120, of_decide_eq_true rfl⟩
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.split ⟨69, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨124, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨24, of_decide_eq_true rfl⟩
                                        (.accept ⟨1424, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1425, of_decide_eq_true rfl⟩))
                                        (.reject ⟨655, of_decide_eq_true rfl⟩))
                                        (.reject ⟨647, of_decide_eq_true rfl⟩))
                                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                                        (.split ⟨24, of_decide_eq_true rfl⟩
                                        (.accept ⟨1430, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1431, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨266, of_decide_eq_true rfl⟩))
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.reject ⟨46, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.reject ⟨47, of_decide_eq_true rfl⟩)
                                        (.split ⟨93, of_decide_eq_true rfl⟩
                                        (.reject ⟨143, of_decide_eq_true rfl⟩)
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.split ⟨30, of_decide_eq_true rfl⟩
                                        (.split ⟨69, of_decide_eq_true rfl⟩
                                        (.split ⟨24, of_decide_eq_true rfl⟩
                                        (.accept ⟨1435, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1436, of_decide_eq_true rfl⟩))
                                        (.split ⟨68, of_decide_eq_true rfl⟩
                                        (.reject ⟨267, of_decide_eq_true rfl⟩)
                                        (.split ⟨77, of_decide_eq_true rfl⟩
                                        (.split ⟨12, of_decide_eq_true rfl⟩
                                        (.split ⟨3, of_decide_eq_true rfl⟩
                                        (.split ⟨95, of_decide_eq_true rfl⟩
                                        (.split ⟨124, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨140, of_decide_eq_true rfl⟩
                                        (.split ⟨24, of_decide_eq_true rfl⟩
                                        (.accept ⟨1439, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1440, of_decide_eq_true rfl⟩))
                                        (.reject ⟨749, of_decide_eq_true rfl⟩))
                                        (.reject ⟨653, of_decide_eq_true rfl⟩))
                                        (.reject ⟨646, of_decide_eq_true rfl⟩))
                                        (.reject ⟨508, of_decide_eq_true rfl⟩))
                                        (.reject ⟨8, of_decide_eq_true rfl⟩))
                                        (.reject ⟨51, of_decide_eq_true rfl⟩))
                                        (.reject ⟨373, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨649, of_decide_eq_true rfl⟩))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨624, of_decide_eq_true rfl⟩))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨566, of_decide_eq_true rfl⟩))
                                        (.reject ⟨445, of_decide_eq_true rfl⟩))))))
                                        (.reject ⟨642, of_decide_eq_true rfl⟩))
                                        (.reject ⟨153, of_decide_eq_true rfl⟩))
                                        (.reject ⟨28, of_decide_eq_true rfl⟩))
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.split ⟨69, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.reject ⟨354, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨24, of_decide_eq_true rfl⟩
                                        (.accept ⟨1452, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1453, of_decide_eq_true rfl⟩))
                                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                                        (.reject ⟨730, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨266, of_decide_eq_true rfl⟩))
                                        (.reject ⟨44, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨306, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨615, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨541, of_decide_eq_true rfl⟩)))
                                      (.reject ⟨506, of_decide_eq_true rfl⟩)))))
                              (.reject ⟨191, of_decide_eq_true rfl⟩)))
                          (.reject ⟨468, of_decide_eq_true rfl⟩)))))
                  (.reject ⟨148, of_decide_eq_true rfl⟩)))))))))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch223Checked : Certificate.checkMask projection candidates clauses
    583306421380553013444361006127926373670977536
    89660416000653568002038945090331689002082864
    certificateBranch223 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch221 : Certificate 149 1467 991 :=
  .split ⟨90, of_decide_eq_true rfl⟩ certificateBranch222
    certificateBranch223

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch221Checked : Certificate.checkMask projection candidates clauses
    583306421380553012206420966842546098771853312
    89660416000653568002038945090331689002082864
    certificateBranch221 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553012206420966842546098771853312
    89660416000653568002038945090331689002082864
    583306421380553013444361006127926373670977536
    89660416000653569239978984375711963901207088
    ⟨90, of_decide_eq_true rfl⟩ certificateBranch222 certificateBranch223
    (by decide +kernel) certificateBranch222Checked certificateBranch223Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch224 : Certificate 149 1467 991 :=
  (.reject ⟨439, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch224Checked : Certificate.checkMask projection candidates clauses
    583306421380553012225763779956380165567152128
    89660416000653567982696131976497622206784048
    certificateBranch224 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch220 : Certificate 149 1467 991 :=
  .split ⟨84, of_decide_eq_true rfl⟩ certificateBranch221
    certificateBranch224

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch220Checked : Certificate.checkMask projection candidates clauses
    583306421380553012206420966842546098771853312
    89660416000653567982696131976497622206784048
    certificateBranch220 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553012206420966842546098771853312
    89660416000653567982696131976497622206784048
    583306421380553012225763779956380165567152128
    89660416000653568002038945090331689002082864
    ⟨84, of_decide_eq_true rfl⟩ certificateBranch221 certificateBranch224
    (by decide +kernel) certificateBranch221Checked certificateBranch224Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch225 : Certificate 149 1467 991 :=
  (.reject ⟨455, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch225Checked : Certificate.checkMask projection candidates clauses
    583306421380553012361163471753218633134243840
    89660416000653567827953627065825087844393520
    certificateBranch225 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch219 : Certificate 149 1467 991 :=
  .split ⟨87, of_decide_eq_true rfl⟩ certificateBranch220
    certificateBranch225

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch219Checked : Certificate.checkMask projection candidates clauses
    583306421380553012206420966842546098771853312
    89660416000653567827953627065825087844393520
    certificateBranch219 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553012206420966842546098771853312
    89660416000653567827953627065825087844393520
    583306421380553012361163471753218633134243840
    89660416000653567982696131976497622206784048
    ⟨87, of_decide_eq_true rfl⟩ certificateBranch220 certificateBranch225
    (by decide +kernel) certificateBranch220Checked certificateBranch225Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch226 : Certificate 149 1467 991 :=
  (.reject ⟨430, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch226Checked : Certificate.checkMask projection candidates clauses
    583306421380553012216092373399463132169502720
    89660416000653567818282220508908054446744112
    certificateBranch226 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch218 : Certificate 149 1467 991 :=
  .split ⟨83, of_decide_eq_true rfl⟩ certificateBranch219
    certificateBranch226

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch218Checked : Certificate.checkMask projection candidates clauses
    583306421380553012206420966842546098771853312
    89660416000653567818282220508908054446744112
    certificateBranch218 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553012206420966842546098771853312
    89660416000653567818282220508908054446744112
    583306421380553012216092373399463132169502720
    89660416000653567827953627065825087844393520
    ⟨83, of_decide_eq_true rfl⟩ certificateBranch219 certificateBranch226
    (by decide +kernel) certificateBranch219Checked certificateBranch226Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch227 : Certificate 149 1467 991 :=
  (.reject ⟨225, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch227Checked : Certificate.checkMask projection candidates clauses
    583306421380553012206420966842550496818364416
    89660416000653567818282220508903656400233008
    certificateBranch227 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch217 : Certificate 149 1467 991 :=
  .split ⟨42, of_decide_eq_true rfl⟩ certificateBranch218
    certificateBranch227

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch217Checked : Certificate.checkMask projection candidates clauses
    583306421380553012206420966842546098771853312
    89660416000653567818282220508903656400233008
    certificateBranch217 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553012206420966842546098771853312
    89660416000653567818282220508903656400233008
    583306421380553012206420966842550496818364416
    89660416000653567818282220508908054446744112
    ⟨42, of_decide_eq_true rfl⟩ certificateBranch218 certificateBranch227
    (by decide +kernel) certificateBranch218Checked certificateBranch227Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch228 : Certificate 149 1467 991 :=
  (.reject ⟨130, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch228Checked : Certificate.checkMask projection candidates clauses
    583306421380553012206420966842827573748563968
    89660416000653567818282220508622181423522352
    certificateBranch228 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert196 : Certificate 149 1467 991 :=
  .split ⟨48, of_decide_eq_true rfl⟩ certificateBranch217
    certificateBranch228

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert196Checked : Certificate.checkMask projection candidates clauses
    583306421380553012206420966842546098771853312
    89660416000653567818282220508622181423522352
    cert196 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553012206420966842546098771853312
    89660416000653567818282220508622181423522352
    583306421380553012206420966842827573748563968
    89660416000653567818282220508903656400233008
    ⟨48, of_decide_eq_true rfl⟩ certificateBranch217 certificateBranch228
    (by decide +kernel) certificateBranch217Checked certificateBranch228Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert197 : Certificate 149 1467 991 :=
  (.split ⟨11, of_decide_eq_true rfl⟩
    (.split ⟨69, of_decide_eq_true rfl⟩
      (.split ⟨90, of_decide_eq_true rfl⟩
        (.split ⟨24, of_decide_eq_true rfl⟩
          (.split ⟨119, of_decide_eq_true rfl⟩
            (.split ⟨111, of_decide_eq_true rfl⟩
              (.split ⟨48, of_decide_eq_true rfl⟩
                (.split ⟨98, of_decide_eq_true rfl⟩
                  (.split ⟨7, of_decide_eq_true rfl⟩
                    (.split ⟨84, of_decide_eq_true rfl⟩
                      (.split ⟨87, of_decide_eq_true rfl⟩
                        (.split ⟨29, of_decide_eq_true rfl⟩
                          (.split ⟨42, of_decide_eq_true rfl⟩
                            (.split ⟨120, of_decide_eq_true rfl⟩
                              (.split ⟨97, of_decide_eq_true rfl⟩
                                (.split ⟨74, of_decide_eq_true rfl⟩
                                  (.split ⟨73, of_decide_eq_true rfl⟩
                                    (.split ⟨82, of_decide_eq_true rfl⟩
                                      (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨124, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨1281, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1282, of_decide_eq_true rfl⟩))
                                        (.reject ⟨536, of_decide_eq_true rfl⟩))
                                        (.reject ⟨434, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨63, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1353, of_decide_eq_true rfl⟩)
                                        (.reject ⟨537, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨345, of_decide_eq_true rfl⟩))
                                        (.reject ⟨347, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨490, of_decide_eq_true rfl⟩)
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1354, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1441, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨655, of_decide_eq_true rfl⟩))
                                        (.reject ⟨647, of_decide_eq_true rfl⟩))
                                        (.reject ⟨306, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨1285, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1286, of_decide_eq_true rfl⟩))
                                        (.reject ⟨536, of_decide_eq_true rfl⟩))
                                        (.reject ⟨434, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨63, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1357, of_decide_eq_true rfl⟩)
                                        (.reject ⟨537, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨345, of_decide_eq_true rfl⟩))
                                        (.reject ⟨347, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨490, of_decide_eq_true rfl⟩)
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1358, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1445, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨622, of_decide_eq_true rfl⟩))
                                      (.reject ⟨556, of_decide_eq_true rfl⟩))
                                    (.reject ⟨363, of_decide_eq_true rfl⟩))
                                  (.reject ⟨366, of_decide_eq_true rfl⟩))
                                (.split ⟨64, of_decide_eq_true rfl⟩
                                  (.reject ⟨493, of_decide_eq_true rfl⟩)
                                  (.split ⟨39, of_decide_eq_true rfl⟩
                                    (.split ⟨41, of_decide_eq_true rfl⟩
                                      (.reject ⟨347, of_decide_eq_true rfl⟩)
                                      (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.split ⟨63, of_decide_eq_true rfl⟩
                                        (.reject ⟨349, of_decide_eq_true rfl⟩)
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.reject ⟨525, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.accept ⟨1283, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1287, of_decide_eq_true rfl⟩))
                                        (.reject ⟨536, of_decide_eq_true rfl⟩))
                                        (.reject ⟨434, of_decide_eq_true rfl⟩))
                                        (.reject ⟨363, of_decide_eq_true rfl⟩))
                                        (.reject ⟨367, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨124, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1355, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1442, of_decide_eq_true rfl⟩))
                                        (.reject ⟨655, of_decide_eq_true rfl⟩))
                                        (.reject ⟨647, of_decide_eq_true rfl⟩))
                                        (.reject ⟨306, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1359, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1446, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨541, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩)))))
                                    (.reject ⟨191, of_decide_eq_true rfl⟩))))
                              (.reject ⟨642, of_decide_eq_true rfl⟩))
                            (.reject ⟨220, of_decide_eq_true rfl⟩))
                          (.reject ⟨153, of_decide_eq_true rfl⟩))
                        (.reject ⟨138, of_decide_eq_true rfl⟩))
                      (.reject ⟨133, of_decide_eq_true rfl⟩))
                    (.reject ⟨28, of_decide_eq_true rfl⟩))
                  (.split ⟨7, of_decide_eq_true rfl⟩
                    (.reject ⟨354, of_decide_eq_true rfl⟩)
                    (.split ⟨135, of_decide_eq_true rfl⟩
                      (.split ⟨101, of_decide_eq_true rfl⟩
                        (.split ⟨116, of_decide_eq_true rfl⟩
                          (.split ⟨6, of_decide_eq_true rfl⟩
                            (.split ⟨71, of_decide_eq_true rfl⟩
                              (.reject ⟨497, of_decide_eq_true rfl⟩)
                              (.split ⟨51, of_decide_eq_true rfl⟩
                                (.split ⟨97, of_decide_eq_true rfl⟩
                                  (.split ⟨74, of_decide_eq_true rfl⟩
                                    (.split ⟨73, of_decide_eq_true rfl⟩
                                      (.split ⟨82, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨42, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨63, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨1293, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1365, of_decide_eq_true rfl⟩))
                                        (.reject ⟨494, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨345, of_decide_eq_true rfl⟩))
                                        (.reject ⟨347, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨490, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨1294, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1366, of_decide_eq_true rfl⟩))))
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨536, of_decide_eq_true rfl⟩)
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨537, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1455, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨437, of_decide_eq_true rfl⟩))
                                        (.reject ⟨226, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.reject ⟨353, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨1297, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1298, of_decide_eq_true rfl⟩))
                                        (.reject ⟨536, of_decide_eq_true rfl⟩))
                                        (.reject ⟨434, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨63, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1369, of_decide_eq_true rfl⟩)
                                        (.reject ⟨537, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨345, of_decide_eq_true rfl⟩))
                                        (.reject ⟨347, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨490, of_decide_eq_true rfl⟩)
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1370, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1459, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨622, of_decide_eq_true rfl⟩))
                                        (.reject ⟨556, of_decide_eq_true rfl⟩))
                                      (.reject ⟨363, of_decide_eq_true rfl⟩))
                                    (.reject ⟨366, of_decide_eq_true rfl⟩))
                                  (.split ⟨64, of_decide_eq_true rfl⟩
                                    (.reject ⟨493, of_decide_eq_true rfl⟩)
                                    (.split ⟨39, of_decide_eq_true rfl⟩
                                      (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨347, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.split ⟨63, of_decide_eq_true rfl⟩
                                        (.reject ⟨349, of_decide_eq_true rfl⟩)
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.reject ⟨525, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨42, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨1295, of_decide_eq_true rfl⟩)
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨226, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.reject ⟨353, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1299, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨536, of_decide_eq_true rfl⟩))
                                        (.reject ⟨434, of_decide_eq_true rfl⟩))
                                        (.reject ⟨363, of_decide_eq_true rfl⟩))
                                        (.reject ⟨367, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨42, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1367, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨437, of_decide_eq_true rfl⟩))
                                        (.reject ⟨226, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.reject ⟨353, of_decide_eq_true rfl⟩)
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1371, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1460, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨541, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩)))))
                                      (.reject ⟨191, of_decide_eq_true rfl⟩))))
                                (.reject ⟨306, of_decide_eq_true rfl⟩)))
                            (.reject ⟨26, of_decide_eq_true rfl⟩))
                          (.reject ⟨620, of_decide_eq_true rfl⟩))
                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                      (.reject ⟨730, of_decide_eq_true rfl⟩))))
                (.reject ⟨294, of_decide_eq_true rfl⟩))
              (.reject ⟨563, of_decide_eq_true rfl⟩))
            (.reject ⟨562, of_decide_eq_true rfl⟩))
          (.reject ⟨112, of_decide_eq_true rfl⟩))
        (.split ⟨60, of_decide_eq_true rfl⟩
          (.reject ⟨460, of_decide_eq_true rfl⟩)
          (.split ⟨62, of_decide_eq_true rfl⟩
            (.reject ⟨335, of_decide_eq_true rfl⟩)
            (.split ⟨103, of_decide_eq_true rfl⟩
              (.reject ⟨343, of_decide_eq_true rfl⟩)
              (.split ⟨114, of_decide_eq_true rfl⟩
                (.reject ⟨344, of_decide_eq_true rfl⟩)
                (.split ⟨74, of_decide_eq_true rfl⟩
                  (.reject ⟨461, of_decide_eq_true rfl⟩)
                  (.split ⟨97, of_decide_eq_true rfl⟩
                    (.reject ⟨366, of_decide_eq_true rfl⟩)
                    (.split ⟨25, of_decide_eq_true rfl⟩
                      (.reject ⟨367, of_decide_eq_true rfl⟩)
                      (.split ⟨28, of_decide_eq_true rfl⟩
                        (.split ⟨99, of_decide_eq_true rfl⟩
                          (.reject ⟨463, of_decide_eq_true rfl⟩)
                          (.split ⟨119, of_decide_eq_true rfl⟩
                            (.reject ⟨465, of_decide_eq_true rfl⟩)
                            (.split ⟨125, of_decide_eq_true rfl⟩
                              (.reject ⟨466, of_decide_eq_true rfl⟩)
                              (.split ⟨115, of_decide_eq_true rfl⟩
                                (.split ⟨64, of_decide_eq_true rfl⟩
                                  (.reject ⟨493, of_decide_eq_true rfl⟩)
                                  (.split ⟨39, of_decide_eq_true rfl⟩
                                    (.split ⟨41, of_decide_eq_true rfl⟩
                                      (.reject ⟨347, of_decide_eq_true rfl⟩)
                                      (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.split ⟨63, of_decide_eq_true rfl⟩
                                        (.reject ⟨349, of_decide_eq_true rfl⟩)
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.reject ⟨525, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.split ⟨37, of_decide_eq_true rfl⟩
                                        (.reject ⟨614, of_decide_eq_true rfl⟩)
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨98, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨24, of_decide_eq_true rfl⟩
                                        (.split ⟨29, of_decide_eq_true rfl⟩
                                        (.split ⟨48, of_decide_eq_true rfl⟩
                                        (.split ⟨42, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.split ⟨120, of_decide_eq_true rfl⟩
                                        (.split ⟨30, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.accept ⟨1444, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1448, of_decide_eq_true rfl⟩))
                                        (.reject ⟨649, of_decide_eq_true rfl⟩))
                                        (.reject ⟨642, of_decide_eq_true rfl⟩))
                                        (.reject ⟨636, of_decide_eq_true rfl⟩))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨443, of_decide_eq_true rfl⟩))
                                        (.reject ⟨469, of_decide_eq_true rfl⟩))
                                        (.reject ⟨220, of_decide_eq_true rfl⟩))
                                        (.reject ⟨139, of_decide_eq_true rfl⟩))
                                        (.reject ⟨153, of_decide_eq_true rfl⟩))
                                        (.reject ⟨113, of_decide_eq_true rfl⟩))
                                        (.reject ⟨138, of_decide_eq_true rfl⟩))
                                        (.reject ⟨133, of_decide_eq_true rfl⟩))
                                        (.reject ⟨28, of_decide_eq_true rfl⟩))
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.reject ⟨354, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨24, of_decide_eq_true rfl⟩
                                        (.split ⟨42, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨48, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨1458, of_decide_eq_true rfl⟩)
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨128, of_decide_eq_true rfl⟩))
                                        (.reject ⟨437, of_decide_eq_true rfl⟩))
                                        (.reject ⟨226, of_decide_eq_true rfl⟩))
                                        (.reject ⟨113, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.reject ⟨353, of_decide_eq_true rfl⟩)
                                        (.split ⟨24, of_decide_eq_true rfl⟩
                                        (.accept ⟨1462, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1463, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                                        (.reject ⟨730, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨306, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨615, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨541, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩)))))
                                    (.reject ⟨191, of_decide_eq_true rfl⟩)))
                                (.reject ⟨468, of_decide_eq_true rfl⟩)))))
                        (.reject ⟨148, of_decide_eq_true rfl⟩))))))))))
      (.reject ⟨266, of_decide_eq_true rfl⟩))
    (.reject ⟨39, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert197Checked : Certificate.checkMask projection candidates clauses
    583306421380553012283792219297882365953048576
    89660416000653567740910968053285914242327088
    cert197 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert195 : Certificate 149 1467 991 :=
  .split ⟨86, of_decide_eq_true rfl⟩ cert196
    cert197

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert195Checked : Certificate.checkMask projection candidates clauses
    583306421380553012206420966842546098771853312
    89660416000653567740910968053285914242327088
    cert195 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553012206420966842546098771853312
    89660416000653567740910968053285914242327088
    583306421380553012283792219297882365953048576
    89660416000653567818282220508622181423522352
    ⟨86, of_decide_eq_true rfl⟩ cert196 cert197
    (by decide +kernel) cert196Checked cert197Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert198 : Certificate 149 1467 991 :=
  (.reject ⟨131, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert198Checked : Certificate.checkMask projection candidates clauses
    583306421380553012206420966842546098771984384
    89660416000653567740910968053285914242196016
    cert198 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert194 : Certificate 149 1467 991 :=
  .split ⟨17, of_decide_eq_true rfl⟩ cert195
    cert198

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert194Checked : Certificate.checkMask projection candidates clauses
    583306421380553012206420966842546098771853312
    89660416000653567740910968053285914242196016
    cert194 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553012206420966842546098771853312
    89660416000653567740910968053285914242196016
    583306421380553012206420966842546098771984384
    89660416000653567740910968053285914242327088
    ⟨17, of_decide_eq_true rfl⟩ cert195 cert198
    (by decide +kernel) cert195Checked cert198Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert199 : Certificate 149 1467 991 :=
  (.reject ⟨496, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert199Checked : Certificate.checkMask projection candidates clauses
    583306432014376978485747950073002581014609920
    89660405366829601461583984822829431999439408
    cert199 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert193 : Certificate 149 1467 991 :=
  .split ⟨123, of_decide_eq_true rfl⟩ cert194
    cert199

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert193Checked : Certificate.checkMask projection candidates clauses
    583306421380553012206420966842546098771853312
    89660405366829601461583984822829431999439408
    cert193 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553012206420966842546098771853312
    89660405366829601461583984822829431999439408
    583306432014376978485747950073002581014609920
    89660416000653567740910968053285914242196016
    ⟨123, of_decide_eq_true rfl⟩ cert194 cert199
    (by decide +kernel) cert194Checked cert199Checked

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
