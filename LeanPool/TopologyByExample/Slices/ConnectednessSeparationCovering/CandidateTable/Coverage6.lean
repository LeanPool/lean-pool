/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateTable.Coverage5

/-! # Coverage certificate for the topology profiles -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch79 : Certificate 149 1467 991 :=
  .split ⟨3, of_decide_eq_true rfl⟩ certificateBranch80
    certificateBranch121

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch79Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    349895344476060625681081496162249400656400
    certificateBranch79 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    349895344476060625681081496162249400656400
    535219075753024249283880420846254059914526728
    349895344476060625681081496162249400656408
    ⟨3, of_decide_eq_true rfl⟩ certificateBranch80 certificateBranch121
    (by decide +kernel) certificateBranch80Checked certificateBranch121Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch122 : Certificate 149 1467 991 :=
  (.reject ⟨550, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch122Checked : Certificate.checkMask projection candidates clauses
    535219075753064814103087724187101954417098752
    349895344435495806473778155314354898084368
    certificateBranch122 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch78 : Certificate 149 1467 991 :=
  .split ⟨105, of_decide_eq_true rfl⟩ certificateBranch79
    certificateBranch122

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch78Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    349895344435495806473778155314354898084368
    certificateBranch78 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    349895344435495806473778155314354898084368
    535219075753064814103087724187101954417098752
    349895344476060625681081496162249400656400
    ⟨105, of_decide_eq_true rfl⟩ certificateBranch79 certificateBranch122
    (by decide +kernel) certificateBranch79Checked certificateBranch122Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch123 : Certificate 149 1467 991 :=
  (.reject ⟨112, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch123Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059931303936
    349895344435495806473778155314354881307152
    certificateBranch123 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch77 : Certificate 149 1467 991 :=
  .split ⟨24, of_decide_eq_true rfl⟩ certificateBranch78
    certificateBranch123

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch77Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    349895344435495806473778155314354881307152
    certificateBranch77 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    349895344435495806473778155314354881307152
    535219075753024249283880420846254059931303936
    349895344435495806473778155314354898084368
    ⟨24, of_decide_eq_true rfl⟩ certificateBranch78 certificateBranch123
    (by decide +kernel) certificateBranch78Checked certificateBranch123Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch124 : Certificate 149 1467 991 :=
  (.reject ⟨467, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch124Checked : Certificate.checkMask projection candidates clauses
    535219075753024250521820460131634334813650944
    349895344435494568533738869934079982182928
    certificateBranch124 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch76 : Certificate 149 1467 991 :=
  .split ⟨90, of_decide_eq_true rfl⟩ certificateBranch77
    certificateBranch124

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch76Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    349895344435494568533738869934079982182928
    certificateBranch76 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    349895344435494568533738869934079982182928
    535219075753024250521820460131634334813650944
    349895344435495806473778155314354881307152
    ⟨90, of_decide_eq_true rfl⟩ certificateBranch77 certificateBranch124
    (by decide +kernel) certificateBranch77Checked certificateBranch124Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch125 : Certificate 149 1467 991 :=
  (.reject ⟨436, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch125Checked : Certificate.checkMask projection candidates clauses
    535219075753024249293551827403171093312176128
    349895344435494558862332313017046584533520
    certificateBranch125 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch75 : Certificate 149 1467 991 :=
  .split ⟨83, of_decide_eq_true rfl⟩ certificateBranch76
    certificateBranch125

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch75Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    349895344435494558862332313017046584533520
    certificateBranch75 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    349895344435494558862332313017046584533520
    535219075753024249293551827403171093312176128
    349895344435494568533738869934079982182928
    ⟨83, of_decide_eq_true rfl⟩ certificateBranch76 certificateBranch125
    (by decide +kernel) certificateBranch76Checked certificateBranch125Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch126 : Certificate 149 1467 991 :=
  (.reject ⟨227, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch126Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846258457961037824
    349895344435494558862332313012648538022416
    certificateBranch126 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert120 : Certificate 149 1467 991 :=
  .split ⟨42, of_decide_eq_true rfl⟩ certificateBranch75
    certificateBranch126

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert120Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    349895344435494558862332313012648538022416
    cert120 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    349895344435494558862332313012648538022416
    535219075753024249283880420846258457961037824
    349895344435494558862332313017046584533520
    ⟨42, of_decide_eq_true rfl⟩ certificateBranch75 certificateBranch126
    (by decide +kernel) certificateBranch75Checked certificateBranch126Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert123 : Certificate 149 1467 991 :=
  (.reject ⟨716, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert123Checked : Certificate.checkMask projection candidates clauses
    535220436882491933037734274344683786987372544
    348534214967810806519636089101207933559312
    cert123 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert125 : Certificate 149 1467 991 :=
  (.reject ⟨414, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert125Checked : Certificate.checkMask projection candidates clauses
    535220436882491933038943200164298416162078720
    348534214967810805310710269486578759377424
    cert125 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert127 : Certificate 149 1467 991 :=
  (.reject ⟨415, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert127Checked : Certificate.checkMask projection candidates clauses
    535220436882491933038943200164298416162603008
    1045432502421892778483701465506840055915024
    cert127 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert129 : Certificate 149 1467 991 :=
  (.reject ⟨416, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert129Checked : Certificate.checkMask projection candidates clauses
    535917335169946015012116191360318677459664896
    44950024612029057088382146814783301770813968
    cert129 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert131 : Certificate 149 1467 991 :=
  (.reject ⟨717, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert131Checked : Certificate.checkMask projection candidates clauses
    580518825567007261295187627905615400471625728
    348536873423802375142456077100699319542288
    cert131 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert144 : Certificate 149 1467 991 :=
  (.split ⟨26, of_decide_eq_true rfl⟩
    (.split ⟨90, of_decide_eq_true rfl⟩
      (.split ⟨24, of_decide_eq_true rfl⟩
        (.split ⟨92, of_decide_eq_true rfl⟩
          (.split ⟨25, of_decide_eq_true rfl⟩
            (.split ⟨5, of_decide_eq_true rfl⟩
              (.split ⟨64, of_decide_eq_true rfl⟩
                (.split ⟨63, of_decide_eq_true rfl⟩
                  (.split ⟨74, of_decide_eq_true rfl⟩
                    (.split ⟨83, of_decide_eq_true rfl⟩
                      (.split ⟨97, of_decide_eq_true rfl⟩
                        (.split ⟨99, of_decide_eq_true rfl⟩
                          (.split ⟨105, of_decide_eq_true rfl⟩
                            (.split ⟨143, of_decide_eq_true rfl⟩
                              (.split ⟨85, of_decide_eq_true rfl⟩
                                (.split ⟨20, of_decide_eq_true rfl⟩
                                  (.split ⟨88, of_decide_eq_true rfl⟩
                                    (.split ⟨118, of_decide_eq_true rfl⟩
                                      (.split ⟨30, of_decide_eq_true rfl⟩
                                        (.split ⟨146, of_decide_eq_true rfl⟩
                                        (.split ⟨108, of_decide_eq_true rfl⟩
                                        (.split ⟨52, of_decide_eq_true rfl⟩
                                        (.split ⟨134, of_decide_eq_true rfl⟩
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨96, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨42, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.accept ⟨967, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1017, of_decide_eq_true rfl⟩))
                                        (.split ⟨48, of_decide_eq_true rfl⟩
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.accept ⟨975, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1025, of_decide_eq_true rfl⟩))
                                        (.reject ⟨449, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.reject ⟨350, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1117, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1129, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨632, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.accept ⟨968, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1018, of_decide_eq_true rfl⟩))
                                        (.split ⟨48, of_decide_eq_true rfl⟩
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.accept ⟨976, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1026, of_decide_eq_true rfl⟩))
                                        (.reject ⟨449, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.reject ⟨350, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1118, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1130, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨226, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.reject ⟨353, of_decide_eq_true rfl⟩)
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨48, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.accept ⟨979, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1029, of_decide_eq_true rfl⟩))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.reject ⟨350, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1133, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨632, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.accept ⟨980, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1030, of_decide_eq_true rfl⟩))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.reject ⟨350, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1134, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨449, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨440, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨519, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                                        (.reject ⟨185, of_decide_eq_true rfl⟩))
                                        (.split ⟨48, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨42, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨969, of_decide_eq_true rfl⟩)
                                        (.accept ⟨977, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1019, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1027, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨632, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨184, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨970, of_decide_eq_true rfl⟩)
                                        (.accept ⟨978, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1020, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1028, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.reject ⟨350, of_decide_eq_true rfl⟩)
                                        (.split ⟨96, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1119, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1131, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨632, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨184, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1120, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1132, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨515, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨226, of_decide_eq_true rfl⟩))
                                        (.reject ⟨729, of_decide_eq_true rfl⟩))
                                        (.reject ⟨298, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨654, of_decide_eq_true rfl⟩))
                                        (.reject ⟨304, of_decide_eq_true rfl⟩))
                                        (.reject ⟨733, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨42, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨68, of_decide_eq_true rfl⟩
                                        (.reject ⟨723, of_decide_eq_true rfl⟩)
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.reject ⟨725, of_decide_eq_true rfl⟩)
                                        (.split ⟨48, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.reject ⟨542, of_decide_eq_true rfl⟩)
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.accept ⟨971, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1021, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨632, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨184, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.accept ⟨972, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1022, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.reject ⟨350, of_decide_eq_true rfl⟩)
                                        (.split ⟨96, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨1121, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1122, of_decide_eq_true rfl⟩))
                                        (.reject ⟨515, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨654, of_decide_eq_true rfl⟩))
                                        (.reject ⟨304, of_decide_eq_true rfl⟩))
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.reject ⟨731, of_decide_eq_true rfl⟩)
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.reject ⟨350, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨1125, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1126, of_decide_eq_true rfl⟩))))))
                                        (.reject ⟨297, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.reject ⟨225, of_decide_eq_true rfl⟩))
                                        (.reject ⟨450, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨307, of_decide_eq_true rfl⟩))
                                        (.split ⟨77, of_decide_eq_true rfl⟩
                                        (.split ⟨12, of_decide_eq_true rfl⟩
                                        (.split ⟨3, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨42, of_decide_eq_true rfl⟩
                                        (.split ⟨10, of_decide_eq_true rfl⟩
                                        (.reject ⟨575, of_decide_eq_true rfl⟩)
                                        (.split ⟨110, of_decide_eq_true rfl⟩
                                        (.reject ⟨34, of_decide_eq_true rfl⟩)
                                        (.split ⟨70, of_decide_eq_true rfl⟩
                                        (.reject ⟨584, of_decide_eq_true rfl⟩)
                                        (.split ⟨93, of_decide_eq_true rfl⟩
                                        (.split ⟨134, of_decide_eq_true rfl⟩
                                        (.reject ⟨588, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨107, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨68, of_decide_eq_true rfl⟩
                                        (.reject ⟨723, of_decide_eq_true rfl⟩)
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.reject ⟨725, of_decide_eq_true rfl⟩)
                                        (.split ⟨48, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.reject ⟨542, of_decide_eq_true rfl⟩)
                                        (.split ⟨140, of_decide_eq_true rfl⟩
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨111, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.accept ⟨973, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1023, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨632, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨586, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨364, of_decide_eq_true rfl⟩))
                                        (.reject ⟨184, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.accept ⟨974, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1024, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨304, of_decide_eq_true rfl⟩))
                                        (.reject ⟨731, of_decide_eq_true rfl⟩))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.reject ⟨350, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨111, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1123, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1127, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨632, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨586, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨364, of_decide_eq_true rfl⟩))
                                        (.reject ⟨184, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1124, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1128, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨749, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨297, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨653, of_decide_eq_true rfl⟩))
                                        (.reject ⟨589, of_decide_eq_true rfl⟩))
                                        (.reject ⟨450, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨352, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨226, of_decide_eq_true rfl⟩))
                                        (.reject ⟨353, of_decide_eq_true rfl⟩))
                                        (.reject ⟨441, of_decide_eq_true rfl⟩))
                                        (.reject ⟨8, of_decide_eq_true rfl⟩))
                                        (.reject ⟨51, of_decide_eq_true rfl⟩))
                                        (.reject ⟨379, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨759, of_decide_eq_true rfl⟩))
                                        (.reject ⟨649, of_decide_eq_true rfl⟩))
                                      (.reject ⟨636, of_decide_eq_true rfl⟩))
                                    (.reject ⟨456, of_decide_eq_true rfl⟩))
                                  (.reject ⟨83, of_decide_eq_true rfl⟩))
                                (.reject ⟨443, of_decide_eq_true rfl⟩))
                              (.reject ⟨722, of_decide_eq_true rfl⟩))
                            (.reject ⟨549, of_decide_eq_true rfl⟩))
                          (.reject ⟨536, of_decide_eq_true rfl⟩))
                        (.reject ⟨528, of_decide_eq_true rfl⟩))
                      (.reject ⟨434, of_decide_eq_true rfl⟩))
                    (.reject ⟨367, of_decide_eq_true rfl⟩))
                  (.reject ⟨345, of_decide_eq_true rfl⟩))
                (.reject ⟨348, of_decide_eq_true rfl⟩))
              (.reject ⟨17, of_decide_eq_true rfl⟩))
            (.reject ⟨115, of_decide_eq_true rfl⟩))
          (.reject ⟨495, of_decide_eq_true rfl⟩))
        (.reject ⟨112, of_decide_eq_true rfl⟩))
      (.reject ⟨464, of_decide_eq_true rfl⟩))
    (.reject ⟨118, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert144Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521032314880
    348546178121501830222474414873600304622228
    cert144 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert146 : Certificate 149 1467 991 :=
  (.reject ⟨554, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert146Checked : Certificate.checkMask projection candidates clauses
    580518828225544382503433980394925310037458944
    348546183232669050342695361708307628698260
    cert146 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert148 : Certificate 149 1467 991 :=
  (.reject ⟨704, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert148Checked : Certificate.checkMask projection candidates clauses
    580518828230736679361968808023455806366679040
    3136139327856700084499832517258856487725716
    cert148 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch134 : Certificate 149 1467 991 :=
  (.split ⟨25, of_decide_eq_true rfl⟩
    (.split ⟨64, of_decide_eq_true rfl⟩
      (.split ⟨63, of_decide_eq_true rfl⟩
        (.split ⟨74, of_decide_eq_true rfl⟩
          (.split ⟨73, of_decide_eq_true rfl⟩
            (.split ⟨38, of_decide_eq_true rfl⟩
              (.split ⟨83, of_decide_eq_true rfl⟩
                (.split ⟨97, of_decide_eq_true rfl⟩
                  (.split ⟨99, of_decide_eq_true rfl⟩
                    (.split ⟨82, of_decide_eq_true rfl⟩
                      (.split ⟨117, of_decide_eq_true rfl⟩
                        (.split ⟨118, of_decide_eq_true rfl⟩
                          (.split ⟨134, of_decide_eq_true rfl⟩
                            (.split ⟨136, of_decide_eq_true rfl⟩
                              (.split ⟨122, of_decide_eq_true rfl⟩
                                (.split ⟨87, of_decide_eq_true rfl⟩
                                  (.split ⟨42, of_decide_eq_true rfl⟩
                                    (.split ⟨84, of_decide_eq_true rfl⟩
                                      (.split ⟨26, of_decide_eq_true rfl⟩
                                        (.split ⟨105, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨30, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1067, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1075, of_decide_eq_true rfl⟩))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1153, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1165, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1068, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1076, of_decide_eq_true rfl⟩))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1154, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1166, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1069, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1077, of_decide_eq_true rfl⟩))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1155, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1167, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1070, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1078, of_decide_eq_true rfl⟩))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1156, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1168, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨649, of_decide_eq_true rfl⟩))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨443, of_decide_eq_true rfl⟩))
                                        (.reject ⟨565, of_decide_eq_true rfl⟩))
                                        (.reject ⟨549, of_decide_eq_true rfl⟩))
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.reject ⟨119, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1189, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1205, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1190, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1206, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨306, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1191, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1207, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1192, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1208, of_decide_eq_true rfl⟩))))))
                                      (.reject ⟨439, of_decide_eq_true rfl⟩))
                                    (.reject ⟨226, of_decide_eq_true rfl⟩))
                                  (.split ⟨84, of_decide_eq_true rfl⟩
                                    (.reject ⟨353, of_decide_eq_true rfl⟩)
                                    (.split ⟨17, of_decide_eq_true rfl⟩
                                      (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨26, of_decide_eq_true rfl⟩
                                        (.split ⟨105, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨30, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.accept ⟨1079, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1169, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.accept ⟨1080, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1170, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨649, of_decide_eq_true rfl⟩))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨443, of_decide_eq_true rfl⟩))
                                        (.reject ⟨565, of_decide_eq_true rfl⟩))
                                        (.reject ⟨549, of_decide_eq_true rfl⟩))
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.reject ⟨119, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨1209, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1210, of_decide_eq_true rfl⟩))
                                        (.reject ⟨306, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                                        (.reject ⟨729, of_decide_eq_true rfl⟩)))
                                      (.reject ⟨440, of_decide_eq_true rfl⟩))))
                                (.reject ⟨654, of_decide_eq_true rfl⟩))
                              (.reject ⟨733, of_decide_eq_true rfl⟩))
                            (.split ⟨86, of_decide_eq_true rfl⟩
                              (.split ⟨42, of_decide_eq_true rfl⟩
                                (.split ⟨87, of_decide_eq_true rfl⟩
                                  (.split ⟨84, of_decide_eq_true rfl⟩
                                    (.split ⟨143, of_decide_eq_true rfl⟩
                                      (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨30, of_decide_eq_true rfl⟩
                                        (.split ⟨68, of_decide_eq_true rfl⟩
                                        (.reject ⟨723, of_decide_eq_true rfl⟩)
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.reject ⟨725, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.reject ⟨542, of_decide_eq_true rfl⟩)
                                        (.split ⟨26, of_decide_eq_true rfl⟩
                                        (.split ⟨105, of_decide_eq_true rfl⟩
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨1071, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1072, of_decide_eq_true rfl⟩))
                                        (.reject ⟨654, of_decide_eq_true rfl⟩))
                                        (.reject ⟨731, of_decide_eq_true rfl⟩))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1157, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1161, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1158, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1162, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨549, of_decide_eq_true rfl⟩))
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.reject ⟨119, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1193, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1197, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1194, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1198, of_decide_eq_true rfl⟩))))))))
                                        (.reject ⟨649, of_decide_eq_true rfl⟩))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨443, of_decide_eq_true rfl⟩))
                                      (.reject ⟨721, of_decide_eq_true rfl⟩))
                                    (.reject ⟨439, of_decide_eq_true rfl⟩))
                                  (.reject ⟨455, of_decide_eq_true rfl⟩))
                                (.reject ⟨225, of_decide_eq_true rfl⟩))
                              (.reject ⟨450, of_decide_eq_true rfl⟩)))
                          (.reject ⟨635, of_decide_eq_true rfl⟩))
                        (.reject ⟨622, of_decide_eq_true rfl⟩))
                      (.reject ⟨555, of_decide_eq_true rfl⟩))
                    (.reject ⟨536, of_decide_eq_true rfl⟩))
                  (.reject ⟨526, of_decide_eq_true rfl⟩))
                (.reject ⟨434, of_decide_eq_true rfl⟩))
              (.reject ⟨175, of_decide_eq_true rfl⟩))
            (.reject ⟨363, of_decide_eq_true rfl⟩))
          (.reject ⟨367, of_decide_eq_true rfl⟩))
        (.reject ⟨345, of_decide_eq_true rfl⟩))
      (.reject ⟨348, of_decide_eq_true rfl⟩))
    (.reject ⟨115, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch134Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851554926592
    89551527639697615051197228513873134217079476
    certificateBranch134 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch135 : Certificate 149 1467 991 :=
  (.split ⟨26, of_decide_eq_true rfl⟩
    (.reject ⟨495, of_decide_eq_true rfl⟩)
    (.split ⟨65, of_decide_eq_true rfl⟩
      (.reject ⟨119, of_decide_eq_true rfl⟩)
      (.split ⟨38, of_decide_eq_true rfl⟩
        (.split ⟨134, of_decide_eq_true rfl⟩
          (.split ⟨136, of_decide_eq_true rfl⟩
            (.split ⟨122, of_decide_eq_true rfl⟩
              (.split ⟨97, of_decide_eq_true rfl⟩
                (.split ⟨74, of_decide_eq_true rfl⟩
                  (.split ⟨73, of_decide_eq_true rfl⟩
                    (.split ⟨82, of_decide_eq_true rfl⟩
                      (.split ⟨117, of_decide_eq_true rfl⟩
                        (.split ⟨118, of_decide_eq_true rfl⟩
                          (.split ⟨87, of_decide_eq_true rfl⟩
                            (.split ⟨42, of_decide_eq_true rfl⟩
                              (.split ⟨84, of_decide_eq_true rfl⟩
                                (.split ⟨25, of_decide_eq_true rfl⟩
                                  (.split ⟨83, of_decide_eq_true rfl⟩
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
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1229, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1255, of_decide_eq_true rfl⟩))
                                        (.reject ⟨306, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1233, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1259, of_decide_eq_true rfl⟩)))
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
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1230, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1256, of_decide_eq_true rfl⟩))
                                        (.reject ⟨306, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1234, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1260, of_decide_eq_true rfl⟩)))))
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
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1301, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1327, of_decide_eq_true rfl⟩))
                                        (.reject ⟨306, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1305, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1331, of_decide_eq_true rfl⟩)))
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
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1302, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1328, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1373, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1405, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨306, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1306, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1332, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1379, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1409, of_decide_eq_true rfl⟩))))))
                                    (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                (.reject ⟨439, of_decide_eq_true rfl⟩))
                              (.reject ⟨226, of_decide_eq_true rfl⟩))
                            (.split ⟨84, of_decide_eq_true rfl⟩
                              (.reject ⟨353, of_decide_eq_true rfl⟩)
                              (.split ⟨17, of_decide_eq_true rfl⟩
                                (.split ⟨86, of_decide_eq_true rfl⟩
                                  (.reject ⟨455, of_decide_eq_true rfl⟩)
                                  (.split ⟨135, of_decide_eq_true rfl⟩
                                    (.split ⟨101, of_decide_eq_true rfl⟩
                                      (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨1263, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1264, of_decide_eq_true rfl⟩))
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
                                        (.accept ⟨1335, of_decide_eq_true rfl⟩)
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
                                        (.accept ⟨1336, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1413, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨306, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                      (.reject ⟨542, of_decide_eq_true rfl⟩))
                                    (.reject ⟨729, of_decide_eq_true rfl⟩)))
                                (.reject ⟨440, of_decide_eq_true rfl⟩))))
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
                                    (.split ⟨87, of_decide_eq_true rfl⟩
                                      (.split ⟨42, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1231, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1257, of_decide_eq_true rfl⟩))
                                        (.reject ⟨306, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1235, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1261, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨536, of_decide_eq_true rfl⟩))
                                        (.reject ⟨434, of_decide_eq_true rfl⟩))
                                        (.reject ⟨363, of_decide_eq_true rfl⟩))
                                        (.reject ⟨367, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1303, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1329, of_decide_eq_true rfl⟩))
                                        (.reject ⟨306, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1307, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1333, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨552, of_decide_eq_true rfl⟩))
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1374, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1406, of_decide_eq_true rfl⟩))
                                        (.reject ⟨306, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1380, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1410, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨226, of_decide_eq_true rfl⟩))
                                      (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.reject ⟨353, of_decide_eq_true rfl⟩)
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1265, of_decide_eq_true rfl⟩)
                                        (.reject ⟨536, of_decide_eq_true rfl⟩))
                                        (.reject ⟨434, of_decide_eq_true rfl⟩))
                                        (.reject ⟨363, of_decide_eq_true rfl⟩))
                                        (.reject ⟨367, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1337, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1414, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨306, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                                        (.reject ⟨729, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨440, of_decide_eq_true rfl⟩))))
                                    (.reject ⟨712, of_decide_eq_true rfl⟩))
                                  (.reject ⟨616, of_decide_eq_true rfl⟩))
                                (.reject ⟨541, of_decide_eq_true rfl⟩)))
                            (.reject ⟨506, of_decide_eq_true rfl⟩)))))
                    (.reject ⟨191, of_decide_eq_true rfl⟩))))
              (.reject ⟨654, of_decide_eq_true rfl⟩))
            (.reject ⟨733, of_decide_eq_true rfl⟩))
          (.split ⟨86, of_decide_eq_true rfl⟩
            (.split ⟨42, of_decide_eq_true rfl⟩
              (.split ⟨87, of_decide_eq_true rfl⟩
                (.split ⟨84, of_decide_eq_true rfl⟩
                  (.split ⟨117, of_decide_eq_true rfl⟩
                    (.split ⟨118, of_decide_eq_true rfl⟩
                      (.split ⟨143, of_decide_eq_true rfl⟩
                        (.split ⟨85, of_decide_eq_true rfl⟩
                          (.split ⟨88, of_decide_eq_true rfl⟩
                            (.split ⟨30, of_decide_eq_true rfl⟩
                              (.split ⟨68, of_decide_eq_true rfl⟩
                                (.reject ⟨723, of_decide_eq_true rfl⟩)
                                (.split ⟨101, of_decide_eq_true rfl⟩
                                  (.reject ⟨725, of_decide_eq_true rfl⟩)
                                  (.split ⟨135, of_decide_eq_true rfl⟩
                                    (.reject ⟨542, of_decide_eq_true rfl⟩)
                                    (.split ⟨97, of_decide_eq_true rfl⟩
                                      (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨82, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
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
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1237, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1242, of_decide_eq_true rfl⟩))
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
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1238, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1243, of_decide_eq_true rfl⟩))))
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
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1309, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1314, of_decide_eq_true rfl⟩))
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
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1310, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1385, of_decide_eq_true rfl⟩))
                                        (.reject ⟨654, of_decide_eq_true rfl⟩))
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1315, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1390, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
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
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1239, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1244, of_decide_eq_true rfl⟩))
                                        (.reject ⟨536, of_decide_eq_true rfl⟩))
                                        (.reject ⟨434, of_decide_eq_true rfl⟩))
                                        (.reject ⟨363, of_decide_eq_true rfl⟩))
                                        (.reject ⟨367, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1311, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1316, of_decide_eq_true rfl⟩))
                                        (.reject ⟨552, of_decide_eq_true rfl⟩))
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1386, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1391, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨541, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨191, of_decide_eq_true rfl⟩)))))))
                              (.reject ⟨649, of_decide_eq_true rfl⟩))
                            (.reject ⟨456, of_decide_eq_true rfl⟩))
                          (.reject ⟨443, of_decide_eq_true rfl⟩))
                        (.reject ⟨721, of_decide_eq_true rfl⟩))
                      (.reject ⟨635, of_decide_eq_true rfl⟩))
                    (.reject ⟨491, of_decide_eq_true rfl⟩))
                  (.reject ⟨439, of_decide_eq_true rfl⟩))
                (.reject ⟨455, of_decide_eq_true rfl⟩))
              (.reject ⟨225, of_decide_eq_true rfl⟩))
            (.reject ⟨450, of_decide_eq_true rfl⟩)))
        (.reject ⟨169, of_decide_eq_true rfl⟩))))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch135Checked : Certificate.checkMask projection candidates clauses
    583306421380553012206420929949057951151423488
    89551527639697610099437071372352034620582580
    certificateBranch135 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch133 : Certificate 149 1467 991 :=
  .split ⟨92, of_decide_eq_true rfl⟩ certificateBranch134
    certificateBranch135

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch133Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851554926592
    89551527639697610099437071372352034620582580
    certificateBranch133 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851554926592
    89551527639697610099437071372352034620582580
    583306421380553012206420929949057951151423488
    89551527639697615051197228513873134217079476
    ⟨92, of_decide_eq_true rfl⟩ certificateBranch134 certificateBranch135
    (by decide +kernel) certificateBranch134Checked certificateBranch135Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch136 : Certificate 149 1467 991 :=
  (.reject ⟨294, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch136Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807818326531637248
    89551527639697610099437071372070559643871924
    certificateBranch136 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch132 : Certificate 149 1467 991 :=
  .split ⟨48, of_decide_eq_true rfl⟩ certificateBranch133
    certificateBranch136

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch132Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851554926592
    89551527639697610099437071372070559643871924
    certificateBranch132 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851554926592
    89551527639697610099437071372070559643871924
    583306421380553007254660772807818326531637248
    89551527639697610099437071372352034620582580
    ⟨48, of_decide_eq_true rfl⟩ certificateBranch133 certificateBranch136
    (by decide +kernel) certificateBranch133Checked certificateBranch136Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch137 : Certificate 149 1467 991 :=
  (.reject ⟨563, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch137Checked : Certificate.checkMask projection candidates clauses
    583306421383149155683928186621802099719536640
    89551527637101461670169657557805311479261876
    certificateBranch137 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch131 : Certificate 149 1467 991 :=
  .split ⟨111, of_decide_eq_true rfl⟩ certificateBranch132
    certificateBranch137

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch131Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851554926592
    89551527637101461670169657557805311479261876
    certificateBranch131 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851554926592
    89551527637101461670169657557805311479261876
    583306421383149155683928186621802099719536640
    89551527639697610099437071372070559643871924
    ⟨111, of_decide_eq_true rfl⟩ certificateBranch132 certificateBranch137
    (by decide +kernel) certificateBranch132Checked certificateBranch137Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch138 : Certificate 149 1467 991 :=
  (.reject ⟨562, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch138Checked : Certificate.checkMask projection candidates clauses
    583306422045167005147118709259440381695098880
    89551526972487463777711721105901781339089588
    certificateBranch138 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch130 : Certificate 149 1467 991 :=
  .split ⟨119, of_decide_eq_true rfl⟩ certificateBranch131
    certificateBranch138

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch130Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851554926592
    89551526972487463777711721105901781339089588
    certificateBranch130 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851554926592
    89551526972487463777711721105901781339089588
    583306422045167005147118709259440381695098880
    89551527637101461670169657557805311479261876
    ⟨119, of_decide_eq_true rfl⟩ certificateBranch131 certificateBranch138
    (by decide +kernel) certificateBranch131Checked certificateBranch138Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch139 : Certificate 149 1467 991 :=
  (.reject ⟨112, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch139Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851571703808
    89551526972487463777711721105901781322312372
    certificateBranch139 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch129 : Certificate 149 1467 991 :=
  .split ⟨24, of_decide_eq_true rfl⟩ certificateBranch130
    certificateBranch139

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch129Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851554926592
    89551526972487463777711721105901781322312372
    certificateBranch129 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851554926592
    89551526972487463777711721105901781322312372
    583306421380553007254660772807536851571703808
    89551526972487463777711721105901781339089588
    ⟨24, of_decide_eq_true rfl⟩ certificateBranch130 certificateBranch139
    (by decide +kernel) certificateBranch130Checked certificateBranch139Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch140 : Certificate 149 1467 991 :=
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
                (.split ⟨92, of_decide_eq_true rfl⟩
                  (.reject ⟨115, of_decide_eq_true rfl⟩)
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
                                      (.split ⟨26, of_decide_eq_true rfl⟩
                                        (.reject ⟨495, of_decide_eq_true rfl⟩)
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.reject ⟨119, of_decide_eq_true rfl⟩)
                                        (.split ⟨38, of_decide_eq_true rfl⟩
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
                                        (.split ⟨134, of_decide_eq_true rfl⟩
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨42, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨24, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.split ⟨30, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1376, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1408, of_decide_eq_true rfl⟩))
                                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                                        (.split ⟨48, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1382, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1412, of_decide_eq_true rfl⟩))
                                        (.reject ⟨298, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨649, of_decide_eq_true rfl⟩))
                                        (.reject ⟨636, of_decide_eq_true rfl⟩))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨443, of_decide_eq_true rfl⟩))
                                        (.reject ⟨469, of_decide_eq_true rfl⟩))
                                        (.split ⟨10, of_decide_eq_true rfl⟩
                                        (.reject ⟨111, of_decide_eq_true rfl⟩)
                                        (.split ⟨110, of_decide_eq_true rfl⟩
                                        (.reject ⟨34, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.accept ⟨1377, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1383, of_decide_eq_true rfl⟩))
                                        (.reject ⟨113, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨226, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.reject ⟨353, of_decide_eq_true rfl⟩)
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨24, of_decide_eq_true rfl⟩
                                        (.accept ⟨1416, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1417, of_decide_eq_true rfl⟩))
                                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                                        (.reject ⟨729, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨440, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨654, of_decide_eq_true rfl⟩))
                                        (.reject ⟨733, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨42, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨30, of_decide_eq_true rfl⟩
                                        (.split ⟨68, of_decide_eq_true rfl⟩
                                        (.reject ⟨723, of_decide_eq_true rfl⟩)
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.reject ⟨725, of_decide_eq_true rfl⟩)
                                        (.split ⟨48, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.reject ⟨542, of_decide_eq_true rfl⟩)
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨24, of_decide_eq_true rfl⟩
                                        (.accept ⟨1387, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1388, of_decide_eq_true rfl⟩))
                                        (.reject ⟨654, of_decide_eq_true rfl⟩))
                                        (.split ⟨24, of_decide_eq_true rfl⟩
                                        (.accept ⟨1392, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1393, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨297, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨649, of_decide_eq_true rfl⟩))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨443, of_decide_eq_true rfl⟩))
                                        (.reject ⟨721, of_decide_eq_true rfl⟩))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨491, of_decide_eq_true rfl⟩))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.reject ⟨225, of_decide_eq_true rfl⟩))
                                        (.reject ⟨450, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨306, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨615, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨541, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨169, of_decide_eq_true rfl⟩)))))))
                                (.reject ⟨191, of_decide_eq_true rfl⟩)))
                            (.reject ⟨468, of_decide_eq_true rfl⟩)))))
                    (.reject ⟨148, of_decide_eq_true rfl⟩))))))))))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch140Checked : Certificate.checkMask projection candidates clauses
    583306421380553008492600812092917126454050816
    89551526972487462539771681820521506423188148
    certificateBranch140 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch128 : Certificate 149 1467 991 :=
  .split ⟨90, of_decide_eq_true rfl⟩ certificateBranch129
    certificateBranch140

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch128Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851554926592
    89551526972487462539771681820521506423188148
    certificateBranch128 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851554926592
    89551526972487462539771681820521506423188148
    583306421380553008492600812092917126454050816
    89551526972487463777711721105901781322312372
    ⟨90, of_decide_eq_true rfl⟩ certificateBranch129 certificateBranch140
    (by decide +kernel) certificateBranch129Checked certificateBranch140Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch141 : Certificate 149 1467 991 :=
  (.reject ⟨307, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch141Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772812040451182297088
    89551526972487462539771681816017906795817652
    certificateBranch141 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch127 : Certificate 149 1467 991 :=
  .split ⟨52, of_decide_eq_true rfl⟩ certificateBranch128
    certificateBranch141

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch127Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851554926592
    89551526972487462539771681816017906795817652
    certificateBranch127 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851554926592
    89551526972487462539771681816017906795817652
    583306421380553007254660772812040451182297088
    89551526972487462539771681820521506423188148
    ⟨52, of_decide_eq_true rfl⟩ certificateBranch128 certificateBranch141
    (by decide +kernel) certificateBranch128Checked certificateBranch141Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch142 : Certificate 149 1467 991 :=
  (.reject ⟨21, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch142Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851554926624
    89551526972487462539771681816017906795817620
    certificateBranch142 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert154 : Certificate 149 1467 991 :=
  .split ⟨5, of_decide_eq_true rfl⟩ certificateBranch127
    certificateBranch142

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert154Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851554926592
    89551526972487462539771681816017906795817620
    cert154 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851554926592
    89551526972487462539771681816017906795817620
    583306421380553007254660772807536851554926624
    89551526972487462539771681816017906795817652
    ⟨5, of_decide_eq_true rfl⟩ certificateBranch127 certificateBranch142
    (by decide +kernel) certificateBranch127Checked certificateBranch142Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert155 : Certificate 149 1467 991 :=
  (.split ⟨77, of_decide_eq_true rfl⟩
    (.split ⟨12, of_decide_eq_true rfl⟩
      (.split ⟨3, of_decide_eq_true rfl⟩
        (.split ⟨84, of_decide_eq_true rfl⟩
          (.split ⟨87, of_decide_eq_true rfl⟩
            (.split ⟨42, of_decide_eq_true rfl⟩
              (.split ⟨97, of_decide_eq_true rfl⟩
                (.split ⟨74, of_decide_eq_true rfl⟩
                  (.split ⟨73, of_decide_eq_true rfl⟩
                    (.split ⟨38, of_decide_eq_true rfl⟩
                      (.split ⟨90, of_decide_eq_true rfl⟩
                        (.split ⟨24, of_decide_eq_true rfl⟩
                          (.split ⟨82, of_decide_eq_true rfl⟩
                            (.split ⟨119, of_decide_eq_true rfl⟩
                              (.split ⟨111, of_decide_eq_true rfl⟩
                                (.split ⟨48, of_decide_eq_true rfl⟩
                                  (.split ⟨10, of_decide_eq_true rfl⟩
                                    (.reject ⟨575, of_decide_eq_true rfl⟩)
                                    (.split ⟨110, of_decide_eq_true rfl⟩
                                      (.reject ⟨34, of_decide_eq_true rfl⟩)
                                      (.split ⟨70, of_decide_eq_true rfl⟩
                                        (.reject ⟨584, of_decide_eq_true rfl⟩)
                                        (.split ⟨93, of_decide_eq_true rfl⟩
                                        (.split ⟨134, of_decide_eq_true rfl⟩
                                        (.reject ⟨588, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨107, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨30, of_decide_eq_true rfl⟩
                                        (.split ⟨68, of_decide_eq_true rfl⟩
                                        (.reject ⟨723, of_decide_eq_true rfl⟩)
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.reject ⟨725, of_decide_eq_true rfl⟩)
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.reject ⟨542, of_decide_eq_true rfl⟩)
                                        (.split ⟨140, of_decide_eq_true rfl⟩
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨5, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨63, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨26, of_decide_eq_true rfl⟩
                                        (.split ⟨105, of_decide_eq_true rfl⟩
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨1073, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1074, of_decide_eq_true rfl⟩))
                                        (.reject ⟨731, of_decide_eq_true rfl⟩))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1159, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1163, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1160, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1164, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨549, of_decide_eq_true rfl⟩))
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.reject ⟨119, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1195, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1199, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1196, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1200, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨536, of_decide_eq_true rfl⟩))
                                        (.reject ⟨434, of_decide_eq_true rfl⟩))
                                        (.reject ⟨345, of_decide_eq_true rfl⟩))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.reject ⟨17, of_decide_eq_true rfl⟩))
                                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                                        (.split ⟨26, of_decide_eq_true rfl⟩
                                        (.reject ⟨495, of_decide_eq_true rfl⟩)
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.reject ⟨119, of_decide_eq_true rfl⟩)
                                        (.split ⟨52, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨5, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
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
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1240, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1245, of_decide_eq_true rfl⟩))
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
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1241, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1246, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨536, of_decide_eq_true rfl⟩))
                                        (.reject ⟨434, of_decide_eq_true rfl⟩))
                                        (.reject ⟨17, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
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
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1312, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1317, of_decide_eq_true rfl⟩))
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
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1313, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1318, of_decide_eq_true rfl⟩))
                                        (.split ⟨136, of_decide_eq_true rfl⟩
                                        (.accept ⟨1389, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1394, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨557, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨749, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨649, of_decide_eq_true rfl⟩))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨443, of_decide_eq_true rfl⟩))
                                        (.reject ⟨721, of_decide_eq_true rfl⟩))
                                        (.reject ⟨653, of_decide_eq_true rfl⟩))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨622, of_decide_eq_true rfl⟩))
                                        (.reject ⟨589, of_decide_eq_true rfl⟩))
                                        (.reject ⟨450, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨352, of_decide_eq_true rfl⟩)))))
                                  (.reject ⟨294, of_decide_eq_true rfl⟩))
                                (.reject ⟨563, of_decide_eq_true rfl⟩))
                              (.reject ⟨562, of_decide_eq_true rfl⟩))
                            (.reject ⟨556, of_decide_eq_true rfl⟩))
                          (.reject ⟨112, of_decide_eq_true rfl⟩))
                        (.reject ⟨461, of_decide_eq_true rfl⟩))
                      (.reject ⟨175, of_decide_eq_true rfl⟩))
                    (.reject ⟨363, of_decide_eq_true rfl⟩))
                  (.reject ⟨366, of_decide_eq_true rfl⟩))
                (.reject ⟨529, of_decide_eq_true rfl⟩))
              (.reject ⟨226, of_decide_eq_true rfl⟩))
            (.reject ⟨353, of_decide_eq_true rfl⟩))
          (.reject ⟨441, of_decide_eq_true rfl⟩))
        (.reject ⟨8, of_decide_eq_true rfl⟩))
      (.reject ⟨51, of_decide_eq_true rfl⟩))
    (.reject ⟨379, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert155Checked : Certificate.checkMask projection candidates clauses
    583306421380877525808319199534320007575502848
    89551526972162943986113255089234750775241364
    cert155 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert153 : Certificate 149 1467 991 :=
  .split ⟨108, of_decide_eq_true rfl⟩ cert154
    cert155

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert153Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851554926592
    89551526972162943986113255089234750775241364
    cert153 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851554926592
    89551526972162943986113255089234750775241364
    583306421380877525808319199534320007575502848
    89551526972487462539771681816017906795817620
    ⟨108, of_decide_eq_true rfl⟩ cert154 cert155
    (by decide +kernel) cert154Checked cert155Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert156 : Certificate 149 1467 991 :=
  (.reject ⟨518, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert156Checked : Certificate.checkMask projection candidates clauses
    583306421380553086482823287071874445098876928
    89551526972162864757950740824897157231291028
    cert156 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert152 : Certificate 149 1467 991 :=
  .split ⟨96, of_decide_eq_true rfl⟩ cert153
    cert156

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert152Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851554926592
    89551526972162864757950740824897157231291028
    cert152 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851554926592
    89551526972162864757950740824897157231291028
    583306421380553086482823287071874445098876928
    89551526972162943986113255089234750775241364
    ⟨96, of_decide_eq_true rfl⟩ cert153 cert156
    (by decide +kernel) cert153Checked cert156Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert157 : Certificate 149 1467 991 :=
  (.reject ⟨413, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert157Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851555975168
    89551526972162864757950740824897157230242452
    cert157 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert151 : Certificate 149 1467 991 :=
  .split ⟨20, of_decide_eq_true rfl⟩ cert152
    cert157

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert151Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851554926592
    89551526972162864757950740824897157230242452
    cert151 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851554926592
    89551526972162864757950740824897157230242452
    583306421380553007254660772807536851555975168
    89551526972162864757950740824897157231291028
    ⟨20, of_decide_eq_true rfl⟩ cert152 cert157
    (by decide +kernel) cert152Checked cert157Checked

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
