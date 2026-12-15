/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateTable.Coverage7

/-! # Coverage certificate for the topology profiles -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch169 : Certificate 149 1467 991 :=
  (.reject ⟨536, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch169Checked : Certificate.checkMask projection candidates clauses
    580518828225463886690319487827930269518135296
    89660405366910816527551625889010011803230768
    certificateBranch169 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch153 : Certificate 149 1467 991 :=
  .split ⟨99, of_decide_eq_true rfl⟩ certificateBranch154
    certificateBranch169

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch153Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910816527551625889010011803230768
    certificateBranch153 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910816527551625889010011803230768
    580518828225463886690319487827930269518135296
    89660405366911450352851740003710760154833456
    ⟨99, of_decide_eq_true rfl⟩ certificateBranch154 certificateBranch169
    (by decide +kernel) certificateBranch154Checked certificateBranch169Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch170 : Certificate 149 1467 991 :=
  (.reject ⟨528, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch170Checked : Certificate.checkMask projection candidates clauses
    580518828225463411321344402241904708254433280
    89660405366910658071226597360334824715330096
    certificateBranch170 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch152 : Certificate 149 1467 991 :=
  .split ⟨97, of_decide_eq_true rfl⟩ certificateBranch153
    certificateBranch170

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch152Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910658071226597360334824715330096
    certificateBranch152 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910658071226597360334824715330096
    580518828225463411321344402241904708254433280
    89660405366910816527551625889010011803230768
    ⟨97, of_decide_eq_true rfl⟩ certificateBranch153 certificateBranch170
    (by decide +kernel) certificateBranch153Checked certificateBranch170Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch171 : Certificate 149 1467 991 :=
  (.reject ⟨128, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch171Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713510996143243264
    89660405366910658071226597360053349738619440
    certificateBranch171 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch151 : Certificate 149 1467 991 :=
  .split ⟨48, of_decide_eq_true rfl⟩ certificateBranch152
    certificateBranch171

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch151Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910658071226597360053349738619440
    certificateBranch151 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910658071226597360053349738619440
    580518828225463252865019373713510996143243264
    89660405366910658071226597360334824715330096
    ⟨48, of_decide_eq_true rfl⟩ certificateBranch152 certificateBranch171
    (by decide +kernel) certificateBranch152Checked certificateBranch171Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch172 : Certificate 149 1467 991 :=
  (.reject ⟨434, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch172Checked : Certificate.checkMask projection candidates clauses
    580518828225463252874690780270146554564182016
    89660405366910658061555190803136316340970032
    certificateBranch172 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch150 : Certificate 149 1467 991 :=
  .split ⟨83, of_decide_eq_true rfl⟩ certificateBranch151
    certificateBranch172

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch150Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910658061555190803136316340970032
    certificateBranch150 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910658061555190803136316340970032
    580518828225463252874690780270146554564182016
    89660405366910658071226597360053349738619440
    ⟨83, of_decide_eq_true rfl⟩ certificateBranch151 certificateBranch172
    (by decide +kernel) certificateBranch151Checked certificateBranch172Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch173 : Certificate 149 1467 991 :=
  (.reject ⟨367, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch173Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865038263179160999747387392
    89660405366910658061536301337204837760115248
    certificateBranch173 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch149 : Certificate 149 1467 991 :=
  .split ⟨74, of_decide_eq_true rfl⟩ certificateBranch150
    certificateBranch173

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch149Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910658061536301337204837760115248
    certificateBranch149 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910658061536301337204837760115248
    580518828225463252865038263179160999747387392
    89660405366910658061555190803136316340970032
    ⟨74, of_decide_eq_true rfl⟩ certificateBranch150 certificateBranch173
    (by decide +kernel) certificateBranch150Checked certificateBranch173Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch174 : Certificate 149 1467 991 :=
  (.reject ⟨345, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch174Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019382936601558021308416
    89660405366910658061536292113832800905339440
    certificateBranch174 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch148 : Certificate 149 1467 991 :=
  .split ⟨63, of_decide_eq_true rfl⟩ certificateBranch149
    certificateBranch174

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch148Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910658061536292113832800905339440
    certificateBranch148 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910658061536292113832800905339440
    580518828225463252865019382936601558021308416
    89660405366910658061536301337204837760115248
    ⟨63, of_decide_eq_true rfl⟩ certificateBranch149 certificateBranch174
    (by decide +kernel) certificateBranch149Checked certificateBranch174Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch175 : Certificate 149 1467 991 :=
  (.reject ⟨348, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch175Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019392159973594876084224
    89660405366910658061536273667088727195787824
    certificateBranch175 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch147 : Certificate 149 1467 991 :=
  .split ⟨64, of_decide_eq_true rfl⟩ certificateBranch148
    certificateBranch175

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch147Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910658061536273667088727195787824
    certificateBranch147 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910658061536273667088727195787824
    580518828225463252865019392159973594876084224
    89660405366910658061536292113832800905339440
    ⟨64, of_decide_eq_true rfl⟩ certificateBranch148 certificateBranch175
    (by decide +kernel) certificateBranch148Checked certificateBranch175Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch176 : Certificate 149 1467 991 :=
  (.reject ⟨115, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch176Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521200087040
    89660405366910658061536273667088727162233392
    certificateBranch176 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch146 : Certificate 149 1467 991 :=
  .split ⟨25, of_decide_eq_true rfl⟩ certificateBranch147
    certificateBranch176

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch146Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910658061536273667088727162233392
    certificateBranch146 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910658061536273667088727162233392
    580518828225463252865019373713229521200087040
    89660405366910658061536273667088727195787824
    ⟨25, of_decide_eq_true rfl⟩ certificateBranch147 certificateBranch176
    (by decide +kernel) certificateBranch147Checked certificateBranch176Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch177 : Certificate 149 1467 991 :=
  (.reject ⟨495, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch177Checked : Certificate.checkMask projection candidates clauses
    580518828225463257816779530854750620763029504
    89660405366910653109776116525567627565736496
    certificateBranch177 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch145 : Certificate 149 1467 991 :=
  .split ⟨92, of_decide_eq_true rfl⟩ certificateBranch146
    certificateBranch177

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch145Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910653109776116525567627565736496
    certificateBranch145 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910653109776116525567627565736496
    580518828225463257816779530854750620763029504
    89660405366910658061536273667088727162233392
    ⟨92, of_decide_eq_true rfl⟩ certificateBranch146 certificateBranch177
    (by decide +kernel) certificateBranch146Checked certificateBranch177Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch178 : Certificate 149 1467 991 :=
  (.reject ⟨112, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch178Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521183309824
    89660405366910653109776116525567627548959280
    certificateBranch178 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch144 : Certificate 149 1467 991 :=
  .split ⟨24, of_decide_eq_true rfl⟩ certificateBranch145
    certificateBranch178

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch144Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910653109776116525567627548959280
    certificateBranch144 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910653109776116525567627548959280
    580518828225463252865019373713229521183309824
    89660405366910653109776116525567627565736496
    ⟨24, of_decide_eq_true rfl⟩ certificateBranch145 certificateBranch178
    (by decide +kernel) certificateBranch145Checked certificateBranch178Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch179 : Certificate 149 1467 991 :=
  (.reject ⟨464, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch179Checked : Certificate.checkMask projection candidates clauses
    580518828225463254102959412998609796065656832
    89660405366910651871836077240187352649835056
    certificateBranch179 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch143 : Certificate 149 1467 991 :=
  .split ⟨90, of_decide_eq_true rfl⟩ certificateBranch144
    certificateBranch179

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch143Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910651871836077240187352649835056
    certificateBranch143 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910651871836077240187352649835056
    580518828225463254102959412998609796065656832
    89660405366910653109776116525567627548959280
    ⟨90, of_decide_eq_true rfl⟩ certificateBranch144 certificateBranch179
    (by decide +kernel) certificateBranch144Checked certificateBranch179Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch180 : Certificate 149 1467 991 :=
  (.reject ⟨118, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch180Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521233641472
    89660405366910651871836077240187352582726192
    certificateBranch180 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert180 : Certificate 149 1467 991 :=
  .split ⟨26, of_decide_eq_true rfl⟩ certificateBranch143
    certificateBranch180

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert180Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910651871836077240187352582726192
    cert180 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366910651871836077240187352582726192
    580518828225463252865019373713229521233641472
    89660405366910651871836077240187352649835056
    ⟨26, of_decide_eq_true rfl⟩ certificateBranch143 certificateBranch180
    (by decide +kernel) certificateBranch143Checked certificateBranch180Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert183 : Certificate 149 1467 991 :=
  (.reject ⟨554, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert183Checked : Certificate.checkMask projection candidates clauses
    580518828225544382503433980394925310171676672
    89660405372021898320118812451359653450752560
    cert183 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert185 : Certificate 149 1467 991 :=
  (.reject ⟨704, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert185Checked : Certificate.checkMask projection candidates clauses
    580518828230736679361968808023455806500896768
    92447998516645929354275949606910202309780016
    cert185 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch198 : Certificate 149 1467 991 :=
  (.split ⟨7, of_decide_eq_true rfl⟩
    (.split ⟨84, of_decide_eq_true rfl⟩
      (.split ⟨87, of_decide_eq_true rfl⟩
        (.split ⟨29, of_decide_eq_true rfl⟩
          (.split ⟨42, of_decide_eq_true rfl⟩
            (.split ⟨120, of_decide_eq_true rfl⟩
              (.split ⟨11, of_decide_eq_true rfl⟩
                (.split ⟨69, of_decide_eq_true rfl⟩
                  (.split ⟨26, of_decide_eq_true rfl⟩
                    (.split ⟨105, of_decide_eq_true rfl⟩
                      (.split ⟨143, of_decide_eq_true rfl⟩
                        (.split ⟨85, of_decide_eq_true rfl⟩
                          (.split ⟨88, of_decide_eq_true rfl⟩
                            (.split ⟨30, of_decide_eq_true rfl⟩
                              (.split ⟨123, of_decide_eq_true rfl⟩
                                (.split ⟨17, of_decide_eq_true rfl⟩
                                  (.split ⟨135, of_decide_eq_true rfl⟩
                                    (.split ⟨101, of_decide_eq_true rfl⟩
                                      (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨124, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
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
                                        (.accept ⟨1081, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1097, of_decide_eq_true rfl⟩))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1171, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1179, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1082, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1098, of_decide_eq_true rfl⟩))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1172, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1180, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨655, of_decide_eq_true rfl⟩))
                                        (.reject ⟨647, of_decide_eq_true rfl⟩)))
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
                                        (.accept ⟨1083, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1099, of_decide_eq_true rfl⟩))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1173, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1181, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                      (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1084, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1100, of_decide_eq_true rfl⟩))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1174, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1182, of_decide_eq_true rfl⟩)))))
                                  (.reject ⟨131, of_decide_eq_true rfl⟩))
                                (.split ⟨65, of_decide_eq_true rfl⟩
                                  (.split ⟨51, of_decide_eq_true rfl⟩
                                    (.reject ⟨660, of_decide_eq_true rfl⟩)
                                    (.split ⟨100, of_decide_eq_true rfl⟩
                                      (.reject ⟨661, of_decide_eq_true rfl⟩)
                                      (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨124, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1085, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1101, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1086, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1102, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨655, of_decide_eq_true rfl⟩))
                                        (.reject ⟨647, of_decide_eq_true rfl⟩)))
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
                                        (.accept ⟨1087, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1103, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1088, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1104, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))))
                                  (.reject ⟨658, of_decide_eq_true rfl⟩)))
                              (.reject ⟨649, of_decide_eq_true rfl⟩))
                            (.reject ⟨456, of_decide_eq_true rfl⟩))
                          (.reject ⟨443, of_decide_eq_true rfl⟩))
                        (.reject ⟨565, of_decide_eq_true rfl⟩))
                      (.reject ⟨549, of_decide_eq_true rfl⟩))
                    (.split ⟨65, of_decide_eq_true rfl⟩
                      (.reject ⟨119, of_decide_eq_true rfl⟩)
                      (.split ⟨123, of_decide_eq_true rfl⟩
                        (.split ⟨17, of_decide_eq_true rfl⟩
                          (.split ⟨135, of_decide_eq_true rfl⟩
                            (.split ⟨101, of_decide_eq_true rfl⟩
                              (.split ⟨116, of_decide_eq_true rfl⟩
                                (.split ⟨6, of_decide_eq_true rfl⟩
                                  (.split ⟨71, of_decide_eq_true rfl⟩
                                    (.reject ⟨497, of_decide_eq_true rfl⟩)
                                    (.split ⟨51, of_decide_eq_true rfl⟩
                                      (.split ⟨124, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1211, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1219, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1212, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1220, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨655, of_decide_eq_true rfl⟩))
                                        (.reject ⟨647, of_decide_eq_true rfl⟩))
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
                                        (.accept ⟨1213, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1221, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                      (.reject ⟨506, of_decide_eq_true rfl⟩))
                                    (.reject ⟨459, of_decide_eq_true rfl⟩))
                                  (.reject ⟨192, of_decide_eq_true rfl⟩))
                                (.reject ⟨199, of_decide_eq_true rfl⟩))
                              (.split ⟨86, of_decide_eq_true rfl⟩
                                (.accept ⟨1214, of_decide_eq_true rfl⟩)
                                (.accept ⟨1222, of_decide_eq_true rfl⟩))))
                          (.reject ⟨131, of_decide_eq_true rfl⟩))
                        (.reject ⟨657, of_decide_eq_true rfl⟩))))
                  (.reject ⟨266, of_decide_eq_true rfl⟩))
                (.split ⟨101, of_decide_eq_true rfl⟩
                  (.reject ⟨46, of_decide_eq_true rfl⟩)
                  (.split ⟨135, of_decide_eq_true rfl⟩
                    (.reject ⟨47, of_decide_eq_true rfl⟩)
                    (.split ⟨86, of_decide_eq_true rfl⟩
                      (.split ⟨93, of_decide_eq_true rfl⟩
                        (.reject ⟨143, of_decide_eq_true rfl⟩)
                        (.split ⟨85, of_decide_eq_true rfl⟩
                          (.split ⟨143, of_decide_eq_true rfl⟩
                            (.split ⟨88, of_decide_eq_true rfl⟩
                              (.split ⟨30, of_decide_eq_true rfl⟩
                                (.split ⟨123, of_decide_eq_true rfl⟩
                                  (.split ⟨17, of_decide_eq_true rfl⟩
                                    (.split ⟨26, of_decide_eq_true rfl⟩
                                      (.split ⟨105, of_decide_eq_true rfl⟩
                                        (.split ⟨69, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.accept ⟨1089, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1175, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.accept ⟨1090, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1176, of_decide_eq_true rfl⟩)))
                                        (.split ⟨68, of_decide_eq_true rfl⟩
                                        (.reject ⟨267, of_decide_eq_true rfl⟩)
                                        (.split ⟨77, of_decide_eq_true rfl⟩
                                        (.split ⟨12, of_decide_eq_true rfl⟩
                                        (.split ⟨3, of_decide_eq_true rfl⟩
                                        (.split ⟨95, of_decide_eq_true rfl⟩
                                        (.split ⟨124, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨140, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.accept ⟨1093, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1177, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.accept ⟨1094, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1178, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨749, of_decide_eq_true rfl⟩))
                                        (.reject ⟨653, of_decide_eq_true rfl⟩))
                                        (.reject ⟨646, of_decide_eq_true rfl⟩))
                                        (.reject ⟨508, of_decide_eq_true rfl⟩))
                                        (.reject ⟨8, of_decide_eq_true rfl⟩))
                                        (.reject ⟨51, of_decide_eq_true rfl⟩))
                                        (.reject ⟨373, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨549, of_decide_eq_true rfl⟩))
                                      (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.reject ⟨119, of_decide_eq_true rfl⟩)
                                        (.split ⟨69, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨1215, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1216, of_decide_eq_true rfl⟩))
                                        (.split ⟨68, of_decide_eq_true rfl⟩
                                        (.reject ⟨267, of_decide_eq_true rfl⟩)
                                        (.split ⟨77, of_decide_eq_true rfl⟩
                                        (.split ⟨12, of_decide_eq_true rfl⟩
                                        (.split ⟨3, of_decide_eq_true rfl⟩
                                        (.split ⟨95, of_decide_eq_true rfl⟩
                                        (.split ⟨124, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨140, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨1217, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1218, of_decide_eq_true rfl⟩))
                                        (.reject ⟨749, of_decide_eq_true rfl⟩))
                                        (.reject ⟨653, of_decide_eq_true rfl⟩))
                                        (.reject ⟨646, of_decide_eq_true rfl⟩))
                                        (.reject ⟨508, of_decide_eq_true rfl⟩))
                                        (.reject ⟨8, of_decide_eq_true rfl⟩))
                                        (.reject ⟨51, of_decide_eq_true rfl⟩))
                                        (.reject ⟨373, of_decide_eq_true rfl⟩))))))
                                    (.reject ⟨131, of_decide_eq_true rfl⟩))
                                  (.split ⟨26, of_decide_eq_true rfl⟩
                                    (.split ⟨105, of_decide_eq_true rfl⟩
                                      (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.reject ⟨660, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.reject ⟨661, of_decide_eq_true rfl⟩)
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨69, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨1091, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1092, of_decide_eq_true rfl⟩))
                                        (.split ⟨68, of_decide_eq_true rfl⟩
                                        (.reject ⟨267, of_decide_eq_true rfl⟩)
                                        (.split ⟨77, of_decide_eq_true rfl⟩
                                        (.split ⟨12, of_decide_eq_true rfl⟩
                                        (.split ⟨3, of_decide_eq_true rfl⟩
                                        (.split ⟨95, of_decide_eq_true rfl⟩
                                        (.split ⟨124, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨140, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨1095, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1096, of_decide_eq_true rfl⟩))
                                        (.reject ⟨749, of_decide_eq_true rfl⟩))
                                        (.reject ⟨653, of_decide_eq_true rfl⟩))
                                        (.reject ⟨646, of_decide_eq_true rfl⟩))
                                        (.reject ⟨508, of_decide_eq_true rfl⟩))
                                        (.reject ⟨8, of_decide_eq_true rfl⟩))
                                        (.reject ⟨51, of_decide_eq_true rfl⟩))
                                        (.reject ⟨373, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨658, of_decide_eq_true rfl⟩))
                                      (.reject ⟨549, of_decide_eq_true rfl⟩))
                                    (.reject ⟨657, of_decide_eq_true rfl⟩)))
                                (.reject ⟨649, of_decide_eq_true rfl⟩))
                              (.reject ⟨456, of_decide_eq_true rfl⟩))
                            (.reject ⟨566, of_decide_eq_true rfl⟩))
                          (.reject ⟨445, of_decide_eq_true rfl⟩)))
                      (.reject ⟨48, of_decide_eq_true rfl⟩)))))
              (.reject ⟨642, of_decide_eq_true rfl⟩))
            (.reject ⟨220, of_decide_eq_true rfl⟩))
          (.reject ⟨153, of_decide_eq_true rfl⟩))
        (.reject ⟨138, of_decide_eq_true rfl⟩))
      (.reject ⟨133, of_decide_eq_true rfl⟩))
    (.reject ⟨28, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch198Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851689144320
    89660406532501361601163655260223895579402800
    certificateBranch198 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch199 : Certificate 149 1467 991 :=
  (.split ⟨7, of_decide_eq_true rfl⟩
    (.reject ⟨354, of_decide_eq_true rfl⟩)
    (.split ⟨17, of_decide_eq_true rfl⟩
      (.split ⟨11, of_decide_eq_true rfl⟩
        (.split ⟨69, of_decide_eq_true rfl⟩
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
                                (.split ⟨87, of_decide_eq_true rfl⟩
                                  (.split ⟨42, of_decide_eq_true rfl⟩
                                    (.split ⟨84, of_decide_eq_true rfl⟩
                                      (.split ⟨123, of_decide_eq_true rfl⟩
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
                                        (.accept ⟨1105, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1109, of_decide_eq_true rfl⟩))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1183, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1185, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1106, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1110, of_decide_eq_true rfl⟩))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1184, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1186, of_decide_eq_true rfl⟩))))
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.reject ⟨660, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.reject ⟨661, of_decide_eq_true rfl⟩)
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1107, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1111, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1108, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1112, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨658, of_decide_eq_true rfl⟩)))
                                      (.reject ⟨439, of_decide_eq_true rfl⟩))
                                    (.reject ⟨226, of_decide_eq_true rfl⟩))
                                  (.split ⟨84, of_decide_eq_true rfl⟩
                                    (.reject ⟨353, of_decide_eq_true rfl⟩)
                                    (.split ⟨86, of_decide_eq_true rfl⟩
                                      (.reject ⟨455, of_decide_eq_true rfl⟩)
                                      (.split ⟨123, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.accept ⟨1113, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1187, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.accept ⟨1114, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1188, of_decide_eq_true rfl⟩)))
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.reject ⟨660, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.reject ⟨661, of_decide_eq_true rfl⟩)
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨1115, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1116, of_decide_eq_true rfl⟩))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨658, of_decide_eq_true rfl⟩))))))
                                (.reject ⟨649, of_decide_eq_true rfl⟩))
                              (.reject ⟨456, of_decide_eq_true rfl⟩))
                            (.reject ⟨443, of_decide_eq_true rfl⟩))
                          (.reject ⟨565, of_decide_eq_true rfl⟩))
                        (.reject ⟨549, of_decide_eq_true rfl⟩))
                      (.split ⟨65, of_decide_eq_true rfl⟩
                        (.reject ⟨119, of_decide_eq_true rfl⟩)
                        (.split ⟨51, of_decide_eq_true rfl⟩
                          (.split ⟨123, of_decide_eq_true rfl⟩
                            (.split ⟨87, of_decide_eq_true rfl⟩
                              (.split ⟨42, of_decide_eq_true rfl⟩
                                (.split ⟨84, of_decide_eq_true rfl⟩
                                  (.split ⟨40, of_decide_eq_true rfl⟩
                                    (.split ⟨41, of_decide_eq_true rfl⟩
                                      (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1223, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1225, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                      (.reject ⟨199, of_decide_eq_true rfl⟩))
                                    (.split ⟨86, of_decide_eq_true rfl⟩
                                      (.accept ⟨1224, of_decide_eq_true rfl⟩)
                                      (.accept ⟨1226, of_decide_eq_true rfl⟩)))
                                  (.reject ⟨439, of_decide_eq_true rfl⟩))
                                (.reject ⟨226, of_decide_eq_true rfl⟩))
                              (.split ⟨84, of_decide_eq_true rfl⟩
                                (.reject ⟨353, of_decide_eq_true rfl⟩)
                                (.split ⟨86, of_decide_eq_true rfl⟩
                                  (.reject ⟨455, of_decide_eq_true rfl⟩)
                                  (.split ⟨40, of_decide_eq_true rfl⟩
                                    (.accept ⟨1227, of_decide_eq_true rfl⟩)
                                    (.accept ⟨1228, of_decide_eq_true rfl⟩)))))
                            (.reject ⟨657, of_decide_eq_true rfl⟩))
                          (.reject ⟨306, of_decide_eq_true rfl⟩)))))
                  (.reject ⟨26, of_decide_eq_true rfl⟩))
                (.reject ⟨620, of_decide_eq_true rfl⟩))
              (.reject ⟨542, of_decide_eq_true rfl⟩))
            (.reject ⟨730, of_decide_eq_true rfl⟩))
          (.reject ⟨266, of_decide_eq_true rfl⟩))
        (.reject ⟨36, of_decide_eq_true rfl⟩))
      (.reject ⟨29, of_decide_eq_true rfl⟩)))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch199Checked : Certificate.checkMask projection candidates clauses
    583306421380553324167310829864887225864945664
    89660406532501044688513598202873521403601456
    certificateBranch199 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch197 : Certificate 149 1467 991 :=
  .split ⟨98, of_decide_eq_true rfl⟩ certificateBranch198
    certificateBranch199

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch197Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851689144320
    89660406532501044688513598202873521403601456
    certificateBranch197 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851689144320
    89660406532501044688513598202873521403601456
    583306421380553324167310829864887225864945664
    89660406532501361601163655260223895579402800
    ⟨98, of_decide_eq_true rfl⟩ certificateBranch198 certificateBranch199
    (by decide +kernel) certificateBranch198Checked certificateBranch199Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch200 : Certificate 149 1467 991 :=
  (.reject ⟨635, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch200Checked : Certificate.checkMask projection candidates clauses
    583306421712860006200889741033488616759230464
    89660406200194045742284629976921756333515312
    certificateBranch200 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch196 : Certificate 149 1467 991 :=
  .split ⟨118, of_decide_eq_true rfl⟩ certificateBranch197
    certificateBranch200

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch196Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851689144320
    89660406200194045742284629976921756333515312
    certificateBranch196 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851689144320
    89660406200194045742284629976921756333515312
    583306421712860006200889741033488616759230464
    89660406532501044688513598202873521403601456
    ⟨118, of_decide_eq_true rfl⟩ certificateBranch197 certificateBranch200
    (by decide +kernel) certificateBranch197Checked certificateBranch200Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch201 : Certificate 149 1467 991 :=
  (.reject ⟨622, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch201Checked : Certificate.checkMask projection candidates clauses
    583306421546706506727775256920512734224187392
    89660406034040546269170145863945873798472240
    certificateBranch201 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch195 : Certificate 149 1467 991 :=
  .split ⟨117, of_decide_eq_true rfl⟩ certificateBranch196
    certificateBranch201

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch195Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851689144320
    89660406034040546269170145863945873798472240
    certificateBranch195 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851689144320
    89660406034040546269170145863945873798472240
    583306421546706506727775256920512734224187392
    89660406200194045742284629976921756333515312
    ⟨117, of_decide_eq_true rfl⟩ certificateBranch196 certificateBranch201
    (by decide +kernel) certificateBranch196Checked certificateBranch201Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch202 : Certificate 149 1467 991 :=
  (.reject ⟨563, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch202Checked : Certificate.checkMask projection candidates clauses
    583306421383149155683928186621802099853754368
    89660406031444397839902732049680625633862192
    certificateBranch202 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch194 : Certificate 149 1467 991 :=
  .split ⟨111, of_decide_eq_true rfl⟩ certificateBranch195
    certificateBranch202

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch194Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851689144320
    89660406031444397839902732049680625633862192
    certificateBranch194 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851689144320
    89660406031444397839902732049680625633862192
    583306421383149155683928186621802099853754368
    89660406034040546269170145863945873798472240
    ⟨111, of_decide_eq_true rfl⟩ certificateBranch195 certificateBranch202
    (by decide +kernel) certificateBranch195Checked certificateBranch202Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch203 : Certificate 149 1467 991 :=
  (.reject ⟨561, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch203Checked : Certificate.checkMask projection candidates clauses
    583306422045167005147118709259440381829316608
    89660405366830399947444795597777095493689904
    certificateBranch203 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch193 : Certificate 149 1467 991 :=
  .split ⟨119, of_decide_eq_true rfl⟩ certificateBranch194
    certificateBranch203

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch193Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366830399947444795597777095493689904
    certificateBranch193 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366830399947444795597777095493689904
    583306422045167005147118709259440381829316608
    89660406031444397839902732049680625633862192
    ⟨119, of_decide_eq_true rfl⟩ certificateBranch194 certificateBranch203
    (by decide +kernel) certificateBranch194Checked certificateBranch203Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch204 : Certificate 149 1467 991 :=
  (.reject ⟨555, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch204Checked : Certificate.checkMask projection candidates clauses
    583306421380553007259496476085995368387969024
    89660405366830399942609092319318578794865200
    certificateBranch204 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch192 : Certificate 149 1467 991 :=
  .split ⟨82, of_decide_eq_true rfl⟩ certificateBranch193
    certificateBranch204

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch192Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366830399942609092319318578794865200
    certificateBranch192 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366830399942609092319318578794865200
    583306421380553007259496476085995368387969024
    89660405366830399947444795597777095493689904
    ⟨82, of_decide_eq_true rfl⟩ certificateBranch193 certificateBranch204
    (by decide +kernel) certificateBranch193Checked certificateBranch204Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch205 : Certificate 149 1467 991 :=
  (.reject ⟨536, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch205Checked : Certificate.checkMask projection candidates clauses
    583306421380553641079960886922237600040747008
    89660405366829766117308978204617830443262512
    certificateBranch205 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch191 : Certificate 149 1467 991 :=
  .split ⟨99, of_decide_eq_true rfl⟩ certificateBranch192
    certificateBranch205

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch191Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829766117308978204617830443262512
    certificateBranch191 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829766117308978204617830443262512
    583306421380553641079960886922237600040747008
    89660405366830399942609092319318578794865200
    ⟨99, of_decide_eq_true rfl⟩ certificateBranch192 certificateBranch205
    (by decide +kernel) certificateBranch192Checked certificateBranch205Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch206 : Certificate 149 1467 991 :=
  (.reject ⟨526, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch206Checked : Certificate.checkMask projection candidates clauses
    583306421380553165710985801336212038777044992
    89660405366829607660983949675942643355361840
    certificateBranch206 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
