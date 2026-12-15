/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateTable.Coverage9

/-! # Coverage certificate for the topology profiles -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert200 : Certificate 149 1467 991 :=
  (.reject ⟨169, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert200Checked : Certificate.checkMask projection candidates clauses
    583306421380553012206420966842546373649760256
    89660405366829601461583984822829157121532464
    cert200 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert192 : Certificate 149 1467 991 :=
  .split ⟨38, of_decide_eq_true rfl⟩ cert193
    cert200

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert192Checked : Certificate.checkMask projection candidates clauses
    583306421380553012206420966842546098771853312
    89660405366829601461583984822829157121532464
    cert192 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553012206420966842546098771853312
    89660405366829601461583984822829157121532464
    583306421380553012206420966842546373649760256
    89660405366829601461583984822829431999439408
    ⟨38, of_decide_eq_true rfl⟩ cert193 cert200
    (by decide +kernel) cert193Checked cert200Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert190 : Certificate 149 1467 991 :=
  .split ⟨65, of_decide_eq_true rfl⟩ cert191
    cert192

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert190Checked : Certificate.checkMask projection candidates clauses
    583306421380553012206420929949057951352750080
    89660405366829601461583984822829157121532464
    cert190 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553012206420929949057951352750080
    89660405366829601461583984822829157121532464
    583306421380553012206420966842546098771853312
    89660405366829601461584021716317304540635696
    ⟨65, of_decide_eq_true rfl⟩ cert191 cert192
    (by decide +kernel) cert191Checked cert192Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert188 : Certificate 149 1467 991 :=
  .split ⟨26, of_decide_eq_true rfl⟩ cert189
    cert190

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert188Checked : Certificate.checkMask projection candidates clauses
    583306421380553012206420929949057951285641216
    89660405366829601461583984822829157121532464
    cert188 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553012206420929949057951285641216
    89660405366829601461583984822829157121532464
    583306421380553012206420929949057951352750080
    89660405366829601461583984822829157188641328
    ⟨26, of_decide_eq_true rfl⟩ cert189 cert190
    (by decide +kernel) cert189Checked cert190Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert186 : Certificate 149 1467 991 :=
  .split ⟨92, of_decide_eq_true rfl⟩ cert187
    cert188

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert186Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829601461583984822829157121532464
    cert186 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851689144320
    89660405366829601461583984822829157121532464
    583306421380553012206420929949057951285641216
    89660405366829606413344141964350256718029360
    ⟨92, of_decide_eq_true rfl⟩ cert187 cert188
    (by decide +kernel) cert187Checked cert188Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert184 : Certificate 149 1467 991 :=
  .split ⟨141, of_decide_eq_true rfl⟩ cert185
    cert186

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert184Checked : Certificate.checkMask projection candidates clauses
    580518828230736679361968808023455806500896768
    89660405366829601461583984822829157121532464
    cert184 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828230736679361968808023455806500896768
    89660405366829601461583984822829157121532464
    583306421380553007254660772807536851689144320
    92447998516645929354275949606910202309780016
    ⟨141, of_decide_eq_true rfl⟩ cert185 cert186
    (by decide +kernel) cert185Checked cert186Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert182 : Certificate 149 1467 991 :=
  .split ⟨112, of_decide_eq_true rfl⟩ cert183
    cert184

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert182Checked : Certificate.checkMask projection candidates clauses
    580518828225544382503433980394925310171676672
    89660405366829601461583984822829157121532464
    cert182 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225544382503433980394925310171676672
    89660405366829601461583984822829157121532464
    580518828230736679361968808023455806500896768
    89660405372021898320118812451359653450752560
    ⟨112, of_decide_eq_true rfl⟩ cert183 cert184
    (by decide +kernel) cert183Checked cert184Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert201 : Certificate 149 1467 991 :=
  (.reject ⟨518, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert201Checked : Certificate.checkMask projection candidates clauses
    580518828225544461731596494659262903715627008
    89660405366829522233421470558491563577582128
    cert201 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert181 : Certificate 149 1467 991 :=
  .split ⟨96, of_decide_eq_true rfl⟩ cert182
    cert201

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert181Checked : Certificate.checkMask projection candidates clauses
    580518828225544382503433980394925310171676672
    89660405366829522233421470558491563577582128
    cert181 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225544382503433980394925310171676672
    89660405366829522233421470558491563577582128
    580518828225544461731596494659262903715627008
    89660405366829601461583984822829157121532464
    ⟨96, of_decide_eq_true rfl⟩ cert182 cert201
    (by decide +kernel) cert182Checked cert201Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert179 : Certificate 149 1467 991 :=
  .split ⟨106, of_decide_eq_true rfl⟩ cert180
    cert181

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert179Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366829522233421470558491563577582128
    cert179 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366829522233421470558491563577582128
    580518828225544382503433980394925310171676672
    89660405366910651871836077240187352582726192
    ⟨106, of_decide_eq_true rfl⟩ cert180 cert181
    (by decide +kernel) cert180Checked cert181Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert202 : Certificate 149 1467 991 :=
  (.reject ⟨733, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert202Checked : Certificate.checkMask projection candidates clauses
    580605940511395013111665997612732053828665344
    89573293080897761986774846658989030915449392
    cert202 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert178 : Certificate 149 1467 991 :=
  .split ⟨136, of_decide_eq_true rfl⟩ cert179
    cert202

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert178Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89573293080897761986774846658989030915449392
    cert178 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89573293080897761986774846658989030915449392
    580605940511395013111665997612732053828665344
    89660405366829522233421470558491563577582128
    ⟨136, of_decide_eq_true rfl⟩ cert179 cert202
    (by decide +kernel) cert179Checked cert202Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert203 : Certificate 149 1467 991 :=
  (.reject ⟨307, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert203Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373717733120793903104
    89573293080897761986774846654485431288078896
    cert203 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert177 : Certificate 149 1467 991 :=
  .split ⟨52, of_decide_eq_true rfl⟩ cert178
    cert203

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert177Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89573293080897761986774846654485431288078896
    cert177 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89573293080897761986774846654485431288078896
    580518828225463252865019373717733120793903104
    89573293080897761986774846658989030915449392
    ⟨52, of_decide_eq_true rfl⟩ cert178 cert203
    (by decide +kernel) cert178Checked cert203Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert204 : Certificate 149 1467 991 :=
  (.reject ⟨21, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert204Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532640
    89573293080897761986774846654485431288078864
    cert204 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert176 : Certificate 149 1467 991 :=
  .split ⟨5, of_decide_eq_true rfl⟩ cert177
    cert204

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert176Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89573293080897761986774846654485431288078864
    cert176 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89573293080897761986774846654485431288078864
    580518828225463252865019373713229521166532640
    89573293080897761986774846654485431288078896
    ⟨5, of_decide_eq_true rfl⟩ cert177 cert204
    (by decide +kernel) cert177Checked cert204Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert205 : Certificate 149 1467 991 :=
  (.reject ⟨584, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert205Checked : Certificate.checkMask projection candidates clauses
    580518828225787771418677800440012677187108864
    89573293080573243433116419927702275267502608
    cert205 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert175 : Certificate 149 1467 991 :=
  .split ⟨108, of_decide_eq_true rfl⟩ cert176
    cert205

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert175Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89573293080573243433116419927702275267502608
    cert175 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89573293080573243433116419927702275267502608
    580518828225787771418677800440012677187108864
    89573293080897761986774846654485431288078864
    ⟨108, of_decide_eq_true rfl⟩ cert176 cert205
    (by decide +kernel) cert176Checked cert205Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert206 : Certificate 149 1467 991 :=
  (.reject ⟨413, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert206Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521167581184
    89573293080573243433116419927702275266454032
    cert206 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert174 : Certificate 149 1467 991 :=
  .split ⟨20, of_decide_eq_true rfl⟩ cert175
    cert206

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert174Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89573293080573243433116419927702275266454032
    cert174 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89573293080573243433116419927702275266454032
    580518828225463252865019373713229521167581184
    89573293080573243433116419927702275267502608
    ⟨20, of_decide_eq_true rfl⟩ cert175 cert206
    (by decide +kernel) cert175Checked cert206Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert207 : Certificate 149 1467 991 :=
  (.reject ⟨300, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert207Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373714355421073375232
    89573293080573243433116419926576375359611408
    cert207 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert173 : Certificate 149 1467 991 :=
  .split ⟨50, of_decide_eq_true rfl⟩ cert174
    cert207

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert173Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89573293080573243433116419926576375359611408
    cert173 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89573293080573243433116419926576375359611408
    580518828225463252865019373714355421073375232
    89573293080573243433116419927702275266454032
    ⟨50, of_decide_eq_true rfl⟩ cert174 cert207
    (by decide +kernel) cert174Checked cert207Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert208 : Certificate 149 1467 991 :=
  (.reject ⟨146, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert208Checked : Certificate.checkMask projection candidates clauses
    669721809019585745431162246803822967190454272
    370312286450750866973546835982929335689744
    cert208 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert172 : Certificate 149 1467 991 :=
  .split ⟨146, of_decide_eq_true rfl⟩ cert173
    cert208

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert172Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    370312286450750866973546835982929335689744
    cert172 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    370312286450750866973546835982929335689744
    669721809019585745431162246803822967190454272
    89573293080573243433116419926576375359611408
    ⟨146, of_decide_eq_true rfl⟩ cert173 cert208
    (by decide +kernel) cert173Checked cert208Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert209 : Certificate 149 1467 991 :=
  (.reject ⟨144, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert209Checked : Certificate.checkMask projection candidates clauses
    580540606296946192926681029688105154332065792
    348534214967810805311890861107296170156560
    cert209 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert171 : Certificate 149 1467 991 :=
  .split ⟨134, of_decide_eq_true rfl⟩ cert172
    cert209

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert171Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    348534214967810805311890861107296170156560
    cert171 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    348534214967810805311890861107296170156560
    580540606296946192926681029688105154332065792
    370312286450750866973546835982929335689744
    ⟨134, of_decide_eq_true rfl⟩ cert172 cert209
    (by decide +kernel) cert172Checked cert209Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert210 : Certificate 149 1467 991 :=
  (.reject ⟨142, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert210Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865020554304850238577836032
    348534214967810805310710269486578758853136
    cert210 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert170 : Certificate 149 1467 991 :=
  .split ⟨70, of_decide_eq_true rfl⟩ cert171
    cert210

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert170Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    348534214967810805310710269486578758853136
    cert170 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    348534214967810805310710269486578758853136
    580518828225463252865020554304850238577836032
    348534214967810805311890861107296170156560
    ⟨70, of_decide_eq_true rfl⟩ cert171 cert210
    (by decide +kernel) cert171Checked cert210Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert132 : Certificate 149 1467 991 :=
  .split ⟨27, of_decide_eq_true rfl⟩ cert133
    cert170

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert132Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521032314880
    348534214967810805310710269486578758853136
    cert132 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521032314880
    348534214967810805310710269486578758853136
    580518828225463252865019373713229521166532608
    348534214967810805310710269486578893070864
    ⟨27, of_decide_eq_true rfl⟩ cert133 cert170
    (by decide +kernel) cert133Checked cert170Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert130 : Certificate 149 1467 991 :=
  .split ⟨121, of_decide_eq_true rfl⟩ cert131
    cert132

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert130Checked : Certificate.checkMask projection candidates clauses
    580518825567007261295187627905615400471625728
    348534214967810805310710269486578758853136
    cert130 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518825567007261295187627905615400471625728
    348534214967810805310710269486578758853136
    580518828225463252865019373713229521032314880
    348536873423802375142456077100699319542288
    ⟨121, of_decide_eq_true rfl⟩ cert131 cert132
    (by decide +kernel) cert131Checked cert132Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert128 : Certificate 149 1467 991 :=
  .split ⟨145, of_decide_eq_true rfl⟩ cert129
    cert130

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert128Checked : Certificate.checkMask projection candidates clauses
    535917335169946015012116191360318677459664896
    348534214967810805310710269486578758853136
    cert128 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535917335169946015012116191360318677459664896
    348534214967810805310710269486578758853136
    580518825567007261295187627905615400471625728
    44950024612029057088382146814783301770813968
    ⟨145, of_decide_eq_true rfl⟩ cert129 cert130
    (by decide +kernel) cert129Checked cert130Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert126 : Certificate 149 1467 991 :=
  .split ⟨139, of_decide_eq_true rfl⟩ cert127
    cert128

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert126Checked : Certificate.checkMask projection candidates clauses
    535220436882491933038943200164298416162603008
    348534214967810805310710269486578758853136
    cert126 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535220436882491933038943200164298416162603008
    348534214967810805310710269486578758853136
    535917335169946015012116191360318677459664896
    1045432502421892778483701465506840055915024
    ⟨139, of_decide_eq_true rfl⟩ cert127 cert128
    (by decide +kernel) cert127Checked cert128Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert124 : Certificate 149 1467 991 :=
  .split ⟨19, of_decide_eq_true rfl⟩ cert125
    cert126

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert124Checked : Certificate.checkMask projection candidates clauses
    535220436882491933038943200164298416162078720
    348534214967810805310710269486578758853136
    cert124 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535220436882491933038943200164298416162078720
    348534214967810805310710269486578758853136
    535220436882491933038943200164298416162603008
    348534214967810805310710269486578759377424
    ⟨19, of_decide_eq_true rfl⟩ cert125 cert126
    (by decide +kernel) cert125Checked cert126Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert122 : Certificate 149 1467 991 :=
  .split ⟨80, of_decide_eq_true rfl⟩ cert123
    cert124

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert122Checked : Certificate.checkMask projection candidates clauses
    535220436882491933037734274344683786987372544
    348534214967810805310710269486578758853136
    cert122 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535220436882491933037734274344683786987372544
    348534214967810805310710269486578758853136
    535220436882491933038943200164298416162078720
    348534214967810806519636089101207933559312
    ⟨80, of_decide_eq_true rfl⟩ cert123 cert124
    (by decide +kernel) cert123Checked cert124Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert211 : Certificate 149 1467 991 :=
  (.reject ⟨391, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert211Checked : Certificate.checkMask projection candidates clauses
    535220436882491933038036505799587444281049088
    348534214967810805008478814582921465176592
    cert211 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert121 : Certificate 149 1467 991 :=
  .split ⟨78, of_decide_eq_true rfl⟩ cert122
    cert211

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert121Checked : Certificate.checkMask projection candidates clauses
    535220436882491933037734274344683786987372544
    348534214967810805008478814582921465176592
    cert121 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535220436882491933037734274344683786987372544
    348534214967810805008478814582921465176592
    535220436882491933038036505799587444281049088
    348534214967810805310710269486578758853136
    ⟨78, of_decide_eq_true rfl⟩ cert122 cert211
    (by decide +kernel) cert122Checked cert211Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert119 : Certificate 149 1467 991 :=
  .split ⟨130, of_decide_eq_true rfl⟩ cert120
    cert121

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert119Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    348534214967810805008478814582921465176592
    cert119 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    348534214967810805008478814582921465176592
    535220436882491933037734274344683786987372544
    349895344435494558862332313012648538022416
    ⟨130, of_decide_eq_true rfl⟩ cert120 cert121
    (by decide +kernel) cert120Checked cert121Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert212 : Certificate 149 1467 991 :=
  (.reject ⟨360, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert212Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283885143212736929559740416
    348534214967810805003756448100051819962896
    cert212 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert118 : Certificate 149 1467 991 :=
  .split ⟨72, of_decide_eq_true rfl⟩ cert119
    cert212

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert118Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    348534214967810805003756448100051819962896
    cert118 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    348534214967810805003756448100051819962896
    535219075753024249283885143212736929559740416
    348534214967810805008478814582921465176592
    ⟨72, of_decide_eq_true rfl⟩ cert119 cert212
    (by decide +kernel) cert119Checked cert212Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert213 : Certificate 149 1467 991 :=
  (.reject ⟨739, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert213Checked : Certificate.checkMask projection candidates clauses
    535567524896751290270466916444264190563057664
    85071240769818417260850089921171431952
    cert213 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert117 : Certificate 149 1467 991 :=
  .split ⟨138, of_decide_eq_true rfl⟩ cert118
    cert213

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert117Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    85071240769818417260850089921171431952
    cert117 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    85071240769818417260850089921171431952
    535567524896751290270466916444264190563057664
    348534214967810805003756448100051819962896
    ⟨138, of_decide_eq_true rfl⟩ cert118 cert213
    (by decide +kernel) cert118Checked cert213Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert115 : Certificate 149 1467 991 :=
  .split ⟨67, of_decide_eq_true rfl⟩ cert116
    cert117

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert115Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880273272301470238113792
    85071240769818417260850089921171431952
    cert115 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880273272301470238113792
    85071240769818417260850089921171431952
    535219075753024249283880420846254059914526720
    85071240769818417408424042510847844880
    ⟨67, of_decide_eq_true rfl⟩ cert116 cert117
    (by decide +kernel) cert116Checked cert117Checked

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
