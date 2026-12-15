/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateTable.Coverage10

/-! # Coverage certificate for the topology profiles -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert214 : Certificate 149 1467 991 :=
  (.reject ⟨697, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert214Checked : Certificate.checkMask projection candidates clauses
    535219075753673286391197126725867782279266304
    85070591732711100407396523609130279440
    cert214 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert114 : Certificate 149 1467 991 :=
  .split ⟨109, of_decide_eq_true rfl⟩ cert115
    cert214

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert114Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880273272301470238113792
    85070591732711100407396523609130279440
    cert114 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880273272301470238113792
    85070591732711100407396523609130279440
    535219075753673286391197126725867782279266304
    85071240769818417260850089921171431952
    ⟨109, of_decide_eq_true rfl⟩ cert115 cert214
    (by decide +kernel) cert115Checked cert214Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert215 : Certificate 149 1467 991 :=
  (.reject ⟨32, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert215Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880273272301470238114304
    85070591732711100407396523609130278928
    cert215 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert113 : Certificate 149 1467 991 :=
  .split ⟨9, of_decide_eq_true rfl⟩ cert114
    cert215

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert113Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880273272301470238113792
    85070591732711100407396523609130278928
    cert113 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880273272301470238113792
    85070591732711100407396523609130278928
    535219075753024249283880273272301470238114304
    85070591732711100407396523609130279440
    ⟨9, of_decide_eq_true rfl⟩ cert114 cert215
    (by decide +kernel) cert114Checked cert215Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert216 : Certificate 149 1467 991 :=
  (.reject ⟨695, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert216Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880273272301470238121984
    85070591732711100407396523609130270736
    cert216 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert112 : Certificate 149 1467 991 :=
  .split ⟨13, of_decide_eq_true rfl⟩ cert113
    cert216

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert112Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880273272301470238113792
    85070591732711100407396523609130270736
    cert112 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880273272301470238113792
    85070591732711100407396523609130270736
    535219075753024249283880273272301470238121984
    85070591732711100407396523609130278928
    ⟨13, of_decide_eq_true rfl⟩ cert113 cert216
    (by decide +kernel) cert113Checked cert216Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert110 : Certificate 149 1467 991 :=
  .split ⟨127, of_decide_eq_true rfl⟩ cert111
    cert112

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert110Checked : Certificate.checkMask projection candidates clauses
    535218905611840788814648541584997754354008064
    85070591732711100407396523609130270736
    cert110 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218905611840788814648541584997754354008064
    85070591732711100407396523609130270736
    535219075753024249283880273272301470238113792
    255211775193180332139083827325014376464
    ⟨127, of_decide_eq_true rfl⟩ cert111 cert112
    (by decide +kernel) cert111Checked cert112Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert108 : Certificate 149 1467 991 :=
  .split ⟨102, of_decide_eq_true rfl⟩ cert109
    cert110

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert108Checked : Certificate.checkMask projection candidates clauses
    535218905611835718212247628667391767541186560
    85070591732711100407396523609130270736
    cert108 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218905611835718212247628667391767541186560
    85070591732711100407396523609130270736
    535218905611840788814648541584997754354008064
    85070596803313501320314129595943092240
    ⟨102, of_decide_eq_true rfl⟩ cert109 cert110
    (by decide +kernel) cert109Checked cert110Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert106 : Certificate 149 1467 991 :=
  .split ⟨128, of_decide_eq_true rfl⟩ cert107
    cert108

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert106Checked : Certificate.checkMask projection candidates clauses
    535218565329468797273784165292784335772975104
    85070591732711100407396523609130270736
    cert106 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218565329468797273784165292784335772975104
    85070591732711100407396523609130270736
    535218905611835718212247628667391767541186560
    425352958653649563870771131040898482192
    ⟨128, of_decide_eq_true rfl⟩ cert107 cert108
    (by decide +kernel) cert107Checked cert108Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert104 : Certificate 149 1467 991 :=
  .split ⟨43, of_decide_eq_true rfl⟩ cert105
    cert106

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert104Checked : Certificate.checkMask projection candidates clauses
    535218565329468797273784165292775539679952896
    85070591732711100407396523609130270736
    cert104 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218565329468797273784165292775539679952896
    85070591732711100407396523609130270736
    535218565329468797273784165292784335772975104
    85070591732711100407396532405223292944
    ⟨43, of_decide_eq_true rfl⟩ cert105 cert106
    (by decide +kernel) cert105Checked cert106Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert217 : Certificate 149 1467 991 :=
  (.reject ⟨15, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert217Checked : Certificate.checkMask projection candidates clauses
    535218565329468797273784165292775539679952912
    85070591732711100407396523609130270720
    cert217 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert103 : Certificate 149 1467 991 :=
  .split ⟨4, of_decide_eq_true rfl⟩ cert104
    cert217

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert103Checked : Certificate.checkMask projection candidates clauses
    535218565329468797273784165292775539679952896
    85070591732711100407396523609130270720
    cert103 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218565329468797273784165292775539679952896
    85070591732711100407396523609130270720
    535218565329468797273784165292775539679952912
    85070591732711100407396523609130270736
    ⟨4, of_decide_eq_true rfl⟩ cert104 cert217
    (by decide +kernel) cert104Checked cert217Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert15 : Certificate 149 1467 991 :=
  .split ⟨129, of_decide_eq_true rfl⟩ cert16
    cert103

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert15Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    85070591732711100407396523609130270720
    cert15 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    85070591732711100407396523609130270720
    535218565329468797273784165292775539679952896
    765635325574588027334145738472666693632
    ⟨129, of_decide_eq_true rfl⟩ cert16 cert103
    (by decide +kernel) cert16Checked cert103Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert218 : Certificate 149 1467 991 :=
  (.reject ⟨477, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert218Checked : Certificate.checkMask projection candidates clauses
    535217884764734957872737317114321225941778432
    85070591730235220328825763059332022272
    cert218 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert14 : Certificate 149 1467 991 :=
  .split ⟨91, of_decide_eq_true rfl⟩ cert15
    cert218

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert14Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    85070591730235220328825763059332022272
    cert14 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    85070591730235220328825763059332022272
    535217884764734957872737317114321225941778432
    85070591732711100407396523609130270720
    ⟨91, of_decide_eq_true rfl⟩ cert15 cert218
    (by decide +kernel) cert15Checked cert218Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert219 : Certificate 149 1467 991 :=
  (.reject ⟨394, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert219Checked : Certificate.checkMask projection candidates clauses
    535217884764734955397461701453367990730883072
    85070591730234615865915955744744669184
    cert219 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert13 : Certificate 149 1467 991 :=
  .split ⟨79, of_decide_eq_true rfl⟩ cert14
    cert219

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert13Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    85070591730234615865915955744744669184
    cert13 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    85070591730234615865915955744744669184
    535217884764734955397461701453367990730883072
    85070591730235220328825763059332022272
    ⟨79, of_decide_eq_true rfl⟩ cert14 cert219
    (by decide +kernel) cert14Checked cert219Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert220 : Certificate 149 1467 991 :=
  (.reject ⟨317, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert220Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238615618270181457920
    85070591730234615865843898150706741248
    cert220 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert12 : Certificate 149 1467 991 :=
  .split ⟨56, of_decide_eq_true rfl⟩ cert13
    cert220

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert12Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    85070591730234615865843898150706741248
    cert12 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    85070591730234615865843898150706741248
    535217884764734955396857238615618270181457920
    85070591730234615865915955744744669184
    ⟨56, of_decide_eq_true rfl⟩ cert13 cert220
    (by decide +kernel) cert13Checked cert220Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert221 : Certificate 149 1467 991 :=
  (.reject ⟨284, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert221Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543701413631885312
    85070591730234615865843757413218385920
    cert221 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert11 : Certificate 149 1467 991 :=
  .split ⟨47, of_decide_eq_true rfl⟩ cert12
    cert221

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert11Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    85070591730234615865843757413218385920
    cert11 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    85070591730234615865843757413218385920
    535217884764734955396857238543701413631885312
    85070591730234615865843898150706741248
    ⟨47, of_decide_eq_true rfl⟩ cert12 cert221
    (by decide +kernel) cert12Checked cert221Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert222 : Certificate 149 1467 991 :=
  (.reject ⟨276, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert222Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543631044887707648
    85070591730234615865843687044474208256
    cert222 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert10 : Certificate 149 1467 991 :=
  .split ⟨46, of_decide_eq_true rfl⟩ cert11
    cert222

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert10Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    85070591730234615865843687044474208256
    cert10 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    85070591730234615865843687044474208256
    535217884764734955396857238543631044887707648
    85070591730234615865843757413218385920
    ⟨46, of_decide_eq_true rfl⟩ cert11 cert222
    (by decide +kernel) cert11Checked cert222Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert223 : Certificate 149 1467 991 :=
  (.reject ⟨157, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert223Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560678291013632
    85070591730234615865843687042326724608
    cert223 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert9 : Certificate 149 1467 991 :=
  .split ⟨31, of_decide_eq_true rfl⟩ cert10
    cert223

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert9Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    85070591730234615865843687042326724608
    cert9 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    85070591730234615865843687042326724608
    535217884764734955396857238543560678291013632
    85070591730234615865843687044474208256
    ⟨31, of_decide_eq_true rfl⟩ cert10 cert223
    (by decide +kernel) cert10Checked cert223Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert224 : Certificate 149 1467 991 :=
  (.reject ⟨108, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert224Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676151918592
    85070591730234615865843687042318336000
    cert224 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert8 : Certificate 149 1467 991 :=
  .split ⟨23, of_decide_eq_true rfl⟩ cert9
    cert224

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert8Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    85070591730234615865843687042318336000
    cert8 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    85070591730234615865843687042318336000
    535217884764734955396857238543560676151918592
    85070591730234615865843687042326724608
    ⟨23, of_decide_eq_true rfl⟩ cert9 cert224
    (by decide +kernel) cert9Checked cert224Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert226 : Certificate 149 1467 991 :=
  (.reject ⟨72, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert226Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676147724288
    85070591730234615865843687592069955584
    cert226 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert228 : Certificate 149 1467 991 :=
  (.reject ⟨73, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert228Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543561225903538176
    85070591730544100875665032111038922752
    cert228 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert230 : Certificate 149 1467 991 :=
  (.reject ⟨74, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert230Checked : Certificate.checkMask projection candidates clauses
    535217884764734955706342248364906294628319232
    85070591888690940894372362229402042368
    cert230 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert232 : Certificate 149 1467 991 :=
  (.reject ⟨75, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert232Checked : Certificate.checkMask projection candidates clauses
    535217884764735114162667276893581481716219904
    85236745229707730349956662924849184768
    cert232 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert234 : Certificate 149 1467 991 :=
  (.reject ⟨76, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert234Checked : Certificate.checkMask projection candidates clauses
    535217884930888613635781761006557364251262976
    11150457669857041805383724980011223067131904
    cert234 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert236 : Certificate 149 1467 991 :=
  (.reject ⟨192, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert236Checked : Certificate.checkMask projection candidates clauses
    546368257530153925206549620142881545004253184
    85070591730234615865843689241337397248
    cert236 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert238 : Certificate 149 1467 991 :=
  (.reject ⟨193, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert238Checked : Certificate.checkMask projection candidates clauses
    546368257530153925206549620142883744027508736
    85070591730237033717482916300663554048
    cert238 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert240 : Certificate 149 1467 991 :=
  (.reject ⟨194, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert240Checked : Certificate.checkMask projection candidates clauses
    546368257530153925208967471782113002376921088
    85070592997885216094073088539017347072
    cert240 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert242 : Certificate 149 1467 991 :=
  (.reject ⟨199, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert242Checked : Certificate.checkMask projection candidates clauses
    546368257530155192859567700011514499080126464
    85070591730234615865843688141825769472
    cert242 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert244 : Certificate 149 1467 991 :=
  (.reject ⟨420, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert244Checked : Certificate.checkMask projection candidates clauses
    546368257530155192859567700011515598591754240
    85070591730234615865843687076673880064
    cert244 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert247 : Certificate 149 1467 991 :=
  (.reject ⟨525, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert247Checked : Certificate.checkMask projection candidates clauses
    546368257530155192859567700011515632951492608
    85070591730853585885486377179763965952
    cert247 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert249 : Certificate 149 1467 991 :=
  (.reject ⟨622, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert249Checked : Certificate.checkMask projection candidates clauses
    546368257530155193478537719654205770401054720
    85070591730239451569122145559013228544
    cert249 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert251 : Certificate 149 1467 991 :=
  (.reject ⟨634, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert251Checked : Certificate.checkMask projection candidates clauses
    546368257530155193483373422932664287099879424
    85402898729180844834069638807384489984
    cert251 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert284 : Certificate 149 1467 991 :=
  (.split ⟨2, of_decide_eq_true rfl⟩
    (.split ⟨11, of_decide_eq_true rfl⟩
      (.split ⟨29, of_decide_eq_true rfl⟩
        (.split ⟨69, of_decide_eq_true rfl⟩
          (.split ⟨61, of_decide_eq_true rfl⟩
            (.split ⟨79, of_decide_eq_true rfl⟩
              (.split ⟨98, of_decide_eq_true rfl⟩
                (.split ⟨7, of_decide_eq_true rfl⟩
                  (.split ⟨104, of_decide_eq_true rfl⟩
                    (.split ⟨120, of_decide_eq_true rfl⟩
                      (.split ⟨122, of_decide_eq_true rfl⟩
                        (.split ⟨123, of_decide_eq_true rfl⟩
                          (.split ⟨78, of_decide_eq_true rfl⟩
                            (.split ⟨72, of_decide_eq_true rfl⟩
                              (.split ⟨138, of_decide_eq_true rfl⟩
                                (.split ⟨106, of_decide_eq_true rfl⟩
                                  (.split ⟨26, of_decide_eq_true rfl⟩
                                    (.split ⟨146, of_decide_eq_true rfl⟩
                                      (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨56, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨3, of_decide_eq_true rfl⟩)
                                        (.accept ⟨7, of_decide_eq_true rfl⟩))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨23, of_decide_eq_true rfl⟩))
                                        (.reject ⟨315, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨11, of_decide_eq_true rfl⟩)
                                        (.accept ⟨15, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨102, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨56, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨99, of_decide_eq_true rfl⟩)
                                        (.accept ⟨103, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨172, of_decide_eq_true rfl⟩)
                                        (.accept ⟨176, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨23, of_decide_eq_true rfl⟩))
                                        (.reject ⟨315, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨107, of_decide_eq_true rfl⟩)
                                        (.accept ⟨111, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨180, of_decide_eq_true rfl⟩)
                                        (.accept ⟨184, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨495, of_decide_eq_true rfl⟩))))
                                        (.split ⟨60, of_decide_eq_true rfl⟩
                                        (.reject ⟨195, of_decide_eq_true rfl⟩)
                                        (.split ⟨62, of_decide_eq_true rfl⟩
                                        (.reject ⟨335, of_decide_eq_true rfl⟩)
                                        (.split ⟨103, of_decide_eq_true rfl⟩
                                        (.reject ⟨343, of_decide_eq_true rfl⟩)
                                        (.split ⟨114, of_decide_eq_true rfl⟩
                                        (.reject ⟨344, of_decide_eq_true rfl⟩)
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.reject ⟨426, of_decide_eq_true rfl⟩)
                                        (.split ⟨32, of_decide_eq_true rfl⟩
                                        (.reject ⟨361, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨536, of_decide_eq_true rfl⟩)
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.reject ⟨115, of_decide_eq_true rfl⟩)
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨102, of_decide_eq_true rfl⟩
                                        (.reject ⟨538, of_decide_eq_true rfl⟩)
                                        (.reject ⟨495, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))))))))
                                      (.reject ⟨759, of_decide_eq_true rfl⟩))
                                    (.reject ⟨118, of_decide_eq_true rfl⟩))
                                  (.split ⟨10, of_decide_eq_true rfl⟩
                                    (.reject ⟨196, of_decide_eq_true rfl⟩)
                                    (.split ⟨110, of_decide_eq_true rfl⟩
                                      (.reject ⟨34, of_decide_eq_true rfl⟩)
                                      (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.reject ⟨526, of_decide_eq_true rfl⟩)
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨102, of_decide_eq_true rfl⟩
                                        (.reject ⟨553, of_decide_eq_true rfl⟩)
                                        (.split ⟨26, of_decide_eq_true rfl⟩
                                        (.reject ⟨495, of_decide_eq_true rfl⟩)
                                        (.split ⟨112, of_decide_eq_true rfl⟩
                                        (.reject ⟨554, of_decide_eq_true rfl⟩)
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.reject ⟨566, of_decide_eq_true rfl⟩)
                                        (.split ⟨30, of_decide_eq_true rfl⟩
                                        (.reject ⟨442, of_decide_eq_true rfl⟩)
                                        (.split ⟨146, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨56, of_decide_eq_true rfl⟩
                                        (.split ⟨96, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨119, of_decide_eq_true rfl⟩
                                        (.split ⟨111, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨318, of_decide_eq_true rfl⟩)
                                        (.accept ⟨326, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨374, of_decide_eq_true rfl⟩)
                                        (.accept ⟨382, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨330, of_decide_eq_true rfl⟩)
                                        (.accept ⟨334, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨386, of_decide_eq_true rfl⟩)
                                        (.accept ⟨390, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨594, of_decide_eq_true rfl⟩))
                                        (.reject ⟨558, of_decide_eq_true rfl⟩))
                                        (.reject ⟨552, of_decide_eq_true rfl⟩))
                                        (.split ⟨60, of_decide_eq_true rfl⟩
                                        (.reject ⟨195, of_decide_eq_true rfl⟩)
                                        (.split ⟨62, of_decide_eq_true rfl⟩
                                        (.reject ⟨335, of_decide_eq_true rfl⟩)
                                        (.split ⟨103, of_decide_eq_true rfl⟩
                                        (.reject ⟨343, of_decide_eq_true rfl⟩)
                                        (.split ⟨114, of_decide_eq_true rfl⟩
                                        (.reject ⟨344, of_decide_eq_true rfl⟩)
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.reject ⟨426, of_decide_eq_true rfl⟩)
                                        (.split ⟨32, of_decide_eq_true rfl⟩
                                        (.reject ⟨361, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.reject ⟨363, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨536, of_decide_eq_true rfl⟩)
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.reject ⟨613, of_decide_eq_true rfl⟩)
                                        (.split ⟨37, of_decide_eq_true rfl⟩
                                        (.reject ⟨614, of_decide_eq_true rfl⟩)
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨617, of_decide_eq_true rfl⟩)
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨429, of_decide_eq_true rfl⟩)
                                        (.accept ⟨435, of_decide_eq_true rfl⟩))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨438, of_decide_eq_true rfl⟩)
                                        (.accept ⟨443, of_decide_eq_true rfl⟩)))))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨117, of_decide_eq_true rfl⟩)))))))))
                                        (.reject ⟨13, of_decide_eq_true rfl⟩))
                                        (.reject ⟨518, of_decide_eq_true rfl⟩))
                                        (.reject ⟨318, of_decide_eq_true rfl⟩))
                                        (.reject ⟨302, of_decide_eq_true rfl⟩))
                                        (.reject ⟨24, of_decide_eq_true rfl⟩))
                                        (.reject ⟨169, of_decide_eq_true rfl⟩))
                                        (.split ⟨34, of_decide_eq_true rfl⟩
                                        (.reject ⟨760, of_decide_eq_true rfl⟩)
                                        (.split ⟨44, of_decide_eq_true rfl⟩
                                        (.reject ⟨761, of_decide_eq_true rfl⟩)
                                        (.split ⟨53, of_decide_eq_true rfl⟩
                                        (.reject ⟨236, of_decide_eq_true rfl⟩)
                                        (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.reject ⟨762, of_decide_eq_true rfl⟩)
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨56, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨119, of_decide_eq_true rfl⟩
                                        (.split ⟨111, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨322, of_decide_eq_true rfl⟩)
                                        (.accept ⟨378, of_decide_eq_true rfl⟩))
                                        (.reject ⟨594, of_decide_eq_true rfl⟩))
                                        (.reject ⟨558, of_decide_eq_true rfl⟩))
                                        (.reject ⟨175, of_decide_eq_true rfl⟩))
                                        (.reject ⟨552, of_decide_eq_true rfl⟩))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨23, of_decide_eq_true rfl⟩))
                                        (.reject ⟨315, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.reject ⟨454, of_decide_eq_true rfl⟩))
                                        (.split ⟨60, of_decide_eq_true rfl⟩
                                        (.reject ⟨195, of_decide_eq_true rfl⟩)
                                        (.split ⟨62, of_decide_eq_true rfl⟩
                                        (.reject ⟨335, of_decide_eq_true rfl⟩)
                                        (.split ⟨103, of_decide_eq_true rfl⟩
                                        (.reject ⟨343, of_decide_eq_true rfl⟩)
                                        (.split ⟨114, of_decide_eq_true rfl⟩
                                        (.reject ⟨344, of_decide_eq_true rfl⟩)
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.reject ⟨426, of_decide_eq_true rfl⟩)
                                        (.split ⟨32, of_decide_eq_true rfl⟩
                                        (.reject ⟨361, of_decide_eq_true rfl⟩)
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.reject ⟨363, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨536, of_decide_eq_true rfl⟩)
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.reject ⟨613, of_decide_eq_true rfl⟩)
                                        (.split ⟨37, of_decide_eq_true rfl⟩
                                        (.reject ⟨614, of_decide_eq_true rfl⟩)
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨56, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨432, of_decide_eq_true rfl⟩)
                                        (.reject ⟨451, of_decide_eq_true rfl⟩))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨23, of_decide_eq_true rfl⟩))
                                        (.reject ⟨315, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.reject ⟨451, of_decide_eq_true rfl⟩)
                                        (.split ⟨9, of_decide_eq_true rfl⟩
                                        (.reject ⟨9, of_decide_eq_true rfl⟩)
                                        (.split ⟨96, of_decide_eq_true rfl⟩
                                        (.reject ⟨13, of_decide_eq_true rfl⟩)
                                        (.split ⟨13, of_decide_eq_true rfl⟩
                                        (.reject ⟨32, of_decide_eq_true rfl⟩)
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨440, of_decide_eq_true rfl⟩)
                                        (.accept ⟨445, of_decide_eq_true rfl⟩))))))))))
                                        (.reject ⟨148, of_decide_eq_true
                                          rfl⟩))))))))))))))))))))))))))
                                (.reject ⟨742, of_decide_eq_true rfl⟩))
                              (.reject ⟨358, of_decide_eq_true rfl⟩))
                            (.reject ⟨384, of_decide_eq_true rfl⟩))
                          (.reject ⟨659, of_decide_eq_true rfl⟩))
                        (.reject ⟨654, of_decide_eq_true rfl⟩))
                      (.reject ⟨639, of_decide_eq_true rfl⟩))
                    (.reject ⟨546, of_decide_eq_true rfl⟩))
                  (.reject ⟨28, of_decide_eq_true rfl⟩))
                (.reject ⟨532, of_decide_eq_true rfl⟩))
              (.reject ⟨393, of_decide_eq_true rfl⟩))
            (.reject ⟨341, of_decide_eq_true rfl⟩))
          (.reject ⟨266, of_decide_eq_true rfl⟩))
        (.reject ⟨151, of_decide_eq_true rfl⟩))
      (.reject ⟨37, of_decide_eq_true rfl⟩))
    (.reject ⟨0, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert284Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    3639620403353113194001127417008630987489312
    cert284 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch229 : Certificate 149 1467 991 :=
  (.split ⟨26, of_decide_eq_true rfl⟩
    (.split ⟨146, of_decide_eq_true rfl⟩
      (.split ⟨79, of_decide_eq_true rfl⟩
        (.split ⟨69, of_decide_eq_true rfl⟩
          (.split ⟨11, of_decide_eq_true rfl⟩
            (.split ⟨98, of_decide_eq_true rfl⟩
              (.split ⟨7, of_decide_eq_true rfl⟩
                (.split ⟨87, of_decide_eq_true rfl⟩
                  (.split ⟨4, of_decide_eq_true rfl⟩
                    (.split ⟨29, of_decide_eq_true rfl⟩
                      (.split ⟨56, of_decide_eq_true rfl⟩
                        (.split ⟨6, of_decide_eq_true rfl⟩
                          (.split ⟨72, of_decide_eq_true rfl⟩
                            (.split ⟨84, of_decide_eq_true rfl⟩
                              (.split ⟨120, of_decide_eq_true rfl⟩
                                (.split ⟨122, of_decide_eq_true rfl⟩
                                  (.split ⟨138, of_decide_eq_true rfl⟩
                                    (.split ⟨123, of_decide_eq_true rfl⟩
                                      (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨96, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨19, of_decide_eq_true rfl⟩)
                                        (.accept ⟨27, of_decide_eq_true rfl⟩))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨102, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨115, of_decide_eq_true rfl⟩)
                                        (.accept ⟨119, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨188, of_decide_eq_true rfl⟩)
                                        (.accept ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨495, of_decide_eq_true rfl⟩))))
                                        (.split ⟨60, of_decide_eq_true rfl⟩
                                        (.reject ⟨195, of_decide_eq_true rfl⟩)
                                        (.split ⟨62, of_decide_eq_true rfl⟩
                                        (.reject ⟨335, of_decide_eq_true rfl⟩)
                                        (.split ⟨103, of_decide_eq_true rfl⟩
                                        (.reject ⟨343, of_decide_eq_true rfl⟩)
                                        (.split ⟨114, of_decide_eq_true rfl⟩
                                        (.reject ⟨344, of_decide_eq_true rfl⟩)
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.reject ⟨426, of_decide_eq_true rfl⟩)
                                        (.split ⟨32, of_decide_eq_true rfl⟩
                                        (.reject ⟨361, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨536, of_decide_eq_true rfl⟩)
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.reject ⟨115, of_decide_eq_true rfl⟩)
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨102, of_decide_eq_true rfl⟩
                                        (.reject ⟨538, of_decide_eq_true rfl⟩)
                                        (.reject ⟨495, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))))))))
                                        (.reject ⟨511, of_decide_eq_true rfl⟩))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨384, of_decide_eq_true rfl⟩))
                                        (.reject ⟨131, of_decide_eq_true rfl⟩))
                                        (.reject ⟨123, of_decide_eq_true rfl⟩))
                                      (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.reject ⟨660, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨23, of_decide_eq_true rfl⟩)
                                        (.accept ⟨31, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨536, of_decide_eq_true rfl⟩))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                                        (.reject ⟨496, of_decide_eq_true rfl⟩)))
                                    (.reject ⟨742, of_decide_eq_true rfl⟩))
                                  (.reject ⟨655, of_decide_eq_true rfl⟩))
                                (.reject ⟨642, of_decide_eq_true rfl⟩))
                              (.reject ⟨439, of_decide_eq_true rfl⟩))
                            (.reject ⟨359, of_decide_eq_true rfl⟩))
                          (.reject ⟨23, of_decide_eq_true rfl⟩))
                        (.reject ⟨315, of_decide_eq_true rfl⟩))
                      (.reject ⟨153, of_decide_eq_true rfl⟩))
                    (.reject ⟨12, of_decide_eq_true rfl⟩))
                  (.reject ⟨138, of_decide_eq_true rfl⟩))
                (.reject ⟨28, of_decide_eq_true rfl⟩))
              (.split ⟨123, of_decide_eq_true rfl⟩
                (.split ⟨38, of_decide_eq_true rfl⟩
                  (.split ⟨6, of_decide_eq_true rfl⟩
                    (.split ⟨17, of_decide_eq_true rfl⟩
                      (.split ⟨56, of_decide_eq_true rfl⟩
                        (.split ⟨78, of_decide_eq_true rfl⟩
                          (.split ⟨50, of_decide_eq_true rfl⟩
                            (.split ⟨72, of_decide_eq_true rfl⟩
                              (.split ⟨96, of_decide_eq_true rfl⟩
                                (.split ⟨4, of_decide_eq_true rfl⟩
                                  (.split ⟨138, of_decide_eq_true rfl⟩
                                    (.split ⟨99, of_decide_eq_true rfl⟩
                                      (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨35, of_decide_eq_true rfl⟩)
                                        (.accept ⟨43, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨67, of_decide_eq_true rfl⟩)
                                        (.accept ⟨75, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨51, of_decide_eq_true rfl⟩)
                                        (.accept ⟨59, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨83, of_decide_eq_true rfl⟩)
                                        (.accept ⟨91, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨102, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨123, of_decide_eq_true rfl⟩)
                                        (.accept ⟨130, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨144, of_decide_eq_true rfl⟩)
                                        (.accept ⟨151, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨196, of_decide_eq_true rfl⟩)
                                        (.accept ⟨203, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨218, of_decide_eq_true rfl⟩)
                                        (.accept ⟨225, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨137, of_decide_eq_true rfl⟩)
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨158, of_decide_eq_true rfl⟩)
                                        (.accept ⟨165, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨210, of_decide_eq_true rfl⟩)
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨232, of_decide_eq_true rfl⟩)
                                        (.accept ⟨239, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨495, of_decide_eq_true rfl⟩))))
                                      (.split ⟨60, of_decide_eq_true rfl⟩
                                        (.reject ⟨195, of_decide_eq_true rfl⟩)
                                        (.split ⟨62, of_decide_eq_true rfl⟩
                                        (.reject ⟨335, of_decide_eq_true rfl⟩)
                                        (.split ⟨103, of_decide_eq_true rfl⟩
                                        (.reject ⟨343, of_decide_eq_true rfl⟩)
                                        (.split ⟨114, of_decide_eq_true rfl⟩
                                        (.reject ⟨344, of_decide_eq_true rfl⟩)
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.reject ⟨426, of_decide_eq_true rfl⟩)
                                        (.split ⟨32, of_decide_eq_true rfl⟩
                                        (.reject ⟨361, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨536, of_decide_eq_true rfl⟩)
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.reject ⟨115, of_decide_eq_true rfl⟩)
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨102, of_decide_eq_true rfl⟩
                                        (.reject ⟨538, of_decide_eq_true rfl⟩)
                                        (.reject ⟨495, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))))))))
                                    (.reject ⟨743, of_decide_eq_true rfl⟩))
                                  (.reject ⟨13, of_decide_eq_true rfl⟩))
                                (.reject ⟨511, of_decide_eq_true rfl⟩))
                              (.reject ⟨358, of_decide_eq_true rfl⟩))
                            (.reject ⟨300, of_decide_eq_true rfl⟩))
                          (.reject ⟨384, of_decide_eq_true rfl⟩))
                        (.reject ⟨318, of_decide_eq_true rfl⟩))
                      (.reject ⟨131, of_decide_eq_true rfl⟩))
                    (.reject ⟨24, of_decide_eq_true rfl⟩))
                  (.reject ⟨123, of_decide_eq_true rfl⟩))
                (.split ⟨51, of_decide_eq_true rfl⟩
                  (.reject ⟨660, of_decide_eq_true rfl⟩)
                  (.split ⟨92, of_decide_eq_true rfl⟩
                    (.split ⟨25, of_decide_eq_true rfl⟩
                      (.split ⟨64, of_decide_eq_true rfl⟩
                        (.split ⟨72, of_decide_eq_true rfl⟩
                          (.split ⟨99, of_decide_eq_true rfl⟩
                            (.split ⟨138, of_decide_eq_true rfl⟩
                              (.split ⟨87, of_decide_eq_true rfl⟩
                                (.split ⟨4, of_decide_eq_true rfl⟩
                                  (.split ⟨56, of_decide_eq_true rfl⟩
                                    (.split ⟨6, of_decide_eq_true rfl⟩
                                      (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨39, of_decide_eq_true rfl⟩)
                                        (.accept ⟨47, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨71, of_decide_eq_true rfl⟩)
                                        (.accept ⟨79, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                      (.reject ⟨23, of_decide_eq_true rfl⟩))
                                    (.reject ⟨315, of_decide_eq_true rfl⟩))
                                  (.reject ⟨12, of_decide_eq_true rfl⟩))
                                (.split ⟨86, of_decide_eq_true rfl⟩
                                  (.reject ⟨455, of_decide_eq_true rfl⟩)
                                  (.split ⟨7, of_decide_eq_true rfl⟩
                                    (.split ⟨84, of_decide_eq_true rfl⟩
                                      (.accept ⟨55, of_decide_eq_true rfl⟩)
                                      (.accept ⟨63, of_decide_eq_true rfl⟩))
                                    (.split ⟨17, of_decide_eq_true rfl⟩
                                      (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨56, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨87, of_decide_eq_true rfl⟩)
                                        (.accept ⟨95, of_decide_eq_true rfl⟩))
                                        (.reject ⟨318, of_decide_eq_true rfl⟩))
                                        (.reject ⟨24, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                      (.reject ⟨29, of_decide_eq_true rfl⟩)))))
                              (.reject ⟨741, of_decide_eq_true rfl⟩))
                            (.reject ⟨536, of_decide_eq_true rfl⟩))
                          (.reject ⟨357, of_decide_eq_true rfl⟩))
                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                      (.reject ⟨115, of_decide_eq_true rfl⟩))
                    (.split ⟨64, of_decide_eq_true rfl⟩
                      (.reject ⟨493, of_decide_eq_true rfl⟩)
                      (.split ⟨102, of_decide_eq_true rfl⟩
                        (.split ⟨138, of_decide_eq_true rfl⟩
                          (.reject ⟨496, of_decide_eq_true rfl⟩)
                          (.split ⟨115, of_decide_eq_true rfl⟩
                            (.reject ⟨104, of_decide_eq_true rfl⟩)
                            (.split ⟨99, of_decide_eq_true rfl⟩
                              (.split ⟨87, of_decide_eq_true rfl⟩
                                (.split ⟨4, of_decide_eq_true rfl⟩
                                  (.split ⟨56, of_decide_eq_true rfl⟩
                                    (.split ⟨6, of_decide_eq_true rfl⟩
                                      (.split ⟨72, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨617, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨126, of_decide_eq_true rfl⟩)
                                        (.accept ⟨133, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨147, of_decide_eq_true rfl⟩)
                                        (.accept ⟨154, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨199, of_decide_eq_true rfl⟩)
                                        (.accept ⟨206, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨221, of_decide_eq_true rfl⟩)
                                        (.accept ⟨228, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨381, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨359, of_decide_eq_true rfl⟩))
                                      (.reject ⟨23, of_decide_eq_true rfl⟩))
                                    (.reject ⟨315, of_decide_eq_true rfl⟩))
                                  (.reject ⟨12, of_decide_eq_true rfl⟩))
                                (.split ⟨86, of_decide_eq_true rfl⟩
                                  (.reject ⟨455, of_decide_eq_true rfl⟩)
                                  (.split ⟨7, of_decide_eq_true rfl⟩
                                    (.split ⟨84, of_decide_eq_true rfl⟩
                                      (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨140, of_decide_eq_true rfl⟩)
                                        (.accept ⟨213, of_decide_eq_true rfl⟩))
                                      (.reject ⟨489, of_decide_eq_true rfl⟩))
                                    (.split ⟨17, of_decide_eq_true rfl⟩
                                      (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨56, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨617, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨72, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨161, of_decide_eq_true rfl⟩)
                                        (.accept ⟨168, of_decide_eq_true rfl⟩))
                                        (.reject ⟨357, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨235, of_decide_eq_true rfl⟩)
                                        (.accept ⟨242, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨318, of_decide_eq_true rfl⟩))
                                        (.reject ⟨24, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                      (.reject ⟨29, of_decide_eq_true rfl⟩)))))
                              (.reject ⟨538, of_decide_eq_true rfl⟩))))
                        (.reject ⟨495, of_decide_eq_true rfl⟩)))))))
            (.split ⟨7, of_decide_eq_true rfl⟩
              (.split ⟨84, of_decide_eq_true rfl⟩
                (.split ⟨25, of_decide_eq_true rfl⟩
                  (.reject ⟨42, of_decide_eq_true rfl⟩)
                  (.split ⟨56, of_decide_eq_true rfl⟩
                    (.reject ⟨43, of_decide_eq_true rfl⟩)
                    (.split ⟨92, of_decide_eq_true rfl⟩
                      (.reject ⟨115, of_decide_eq_true rfl⟩)
                      (.split ⟨123, of_decide_eq_true rfl⟩
                        (.reject ⟨82, of_decide_eq_true rfl⟩)
                        (.split ⟨28, of_decide_eq_true rfl⟩
                          (.split ⟨4, of_decide_eq_true rfl⟩
                            (.reject ⟨315, of_decide_eq_true rfl⟩)
                            (.split ⟨9, of_decide_eq_true rfl⟩
                              (.reject ⟨9, of_decide_eq_true rfl⟩)
                              (.split ⟨60, of_decide_eq_true rfl⟩
                                (.reject ⟨10, of_decide_eq_true rfl⟩)
                                (.split ⟨85, of_decide_eq_true rfl⟩
                                  (.reject ⟨11, of_decide_eq_true rfl⟩)
                                  (.split ⟨87, of_decide_eq_true rfl⟩
                                    (.reject ⟨12, of_decide_eq_true rfl⟩)
                                    (.split ⟨96, of_decide_eq_true rfl⟩
                                      (.reject ⟨13, of_decide_eq_true rfl⟩)
                                      (.split ⟨13, of_decide_eq_true rfl⟩
                                        (.reject ⟨32, of_decide_eq_true rfl⟩)
                                        (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.reject ⟨33, of_decide_eq_true rfl⟩)
                                        (.split ⟨98, of_decide_eq_true rfl⟩
                                        (.reject ⟨138, of_decide_eq_true rfl⟩)
                                        (.split ⟨21, of_decide_eq_true rfl⟩
                                        (.reject ⟨316, of_decide_eq_true rfl⟩)
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.reject ⟨318, of_decide_eq_true rfl⟩)
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.reject ⟨66, of_decide_eq_true rfl⟩)
                                        (.split ⟨111, of_decide_eq_true rfl⟩
                                        (.reject ⟨166, of_decide_eq_true rfl⟩)
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.reject ⟨173, of_decide_eq_true rfl⟩)
                                        (.split ⟨16, of_decide_eq_true rfl⟩
                                        (.split ⟨14, of_decide_eq_true rfl⟩
                                        (.reject ⟨61, of_decide_eq_true rfl⟩)
                                        (.split ⟨15, of_decide_eq_true rfl⟩
                                        (.reject ⟨62, of_decide_eq_true rfl⟩)
                                        (.split ⟨68, of_decide_eq_true rfl⟩
                                        (.reject ⟨174, of_decide_eq_true rfl⟩)
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.reject ⟨175, of_decide_eq_true rfl⟩)
                                        (.split ⟨75, of_decide_eq_true rfl⟩
                                        (.reject ⟨176, of_decide_eq_true rfl⟩)
                                        (.split ⟨113, of_decide_eq_true rfl⟩
                                        (.reject ⟨178, of_decide_eq_true rfl⟩)
                                        (.split ⟨33, of_decide_eq_true rfl⟩
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.reject ⟨319, of_decide_eq_true rfl⟩)
                                        (.split ⟨55, of_decide_eq_true rfl⟩
                                        (.reject ⟨320, of_decide_eq_true rfl⟩)
                                        (.split ⟨36, of_decide_eq_true rfl⟩
                                        (.reject ⟨311, of_decide_eq_true rfl⟩)
                                        (.split ⟨133, of_decide_eq_true rfl⟩
                                        (.reject ⟨312, of_decide_eq_true rfl⟩)
                                        (.split ⟨59, of_decide_eq_true rfl⟩
                                        (.reject ⟨321, of_decide_eq_true rfl⟩)
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.reject ⟨322, of_decide_eq_true rfl⟩)
                                        (.split ⟨91, of_decide_eq_true rfl⟩
                                        (.reject ⟨323, of_decide_eq_true rfl⟩)
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.split ⟨109, of_decide_eq_true rfl⟩
                                        (.reject ⟨325, of_decide_eq_true rfl⟩)
                                        (.split ⟨62, of_decide_eq_true rfl⟩
                                        (.reject ⟨335, of_decide_eq_true rfl⟩)
                                        (.split ⟨103, of_decide_eq_true rfl⟩
                                        (.reject ⟨343, of_decide_eq_true rfl⟩)
                                        (.split ⟨114, of_decide_eq_true rfl⟩
                                        (.reject ⟨344, of_decide_eq_true rfl⟩)
                                        (.split ⟨32, of_decide_eq_true rfl⟩
                                        (.reject ⟨361, of_decide_eq_true rfl⟩)
                                        (.split ⟨37, of_decide_eq_true rfl⟩
                                        (.reject ⟨368, of_decide_eq_true rfl⟩)
                                        (.split ⟨30, of_decide_eq_true rfl⟩
                                        (.reject ⟨442, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨19, of_decide_eq_true rfl⟩
                                        (.reject ⟨475, of_decide_eq_true rfl⟩)
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨102, of_decide_eq_true rfl⟩
                                        (.split ⟨138, of_decide_eq_true rfl⟩
                                        (.reject ⟨496, of_decide_eq_true rfl⟩)
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨214, of_decide_eq_true rfl⟩)
                                        (.reject ⟨538, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨495, of_decide_eq_true rfl⟩))))))))))))
                                        (.reject ⟨324, of_decide_eq_true rfl⟩)))))))))
                                        (.reject ⟨182, of_decide_eq_true rfl⟩))))))))
                                        (.reject ⟨60, of_decide_eq_true rfl⟩))))))))))))))))
                          (.reject ⟨148, of_decide_eq_true rfl⟩))))))
                (.reject ⟨38, of_decide_eq_true rfl⟩))
              (.reject ⟨36, of_decide_eq_true rfl⟩)))
          (.reject ⟨271, of_decide_eq_true rfl⟩))
        (.reject ⟨404, of_decide_eq_true rfl⟩))
      (.reject ⟨759, of_decide_eq_true rfl⟩))
    (.reject ⟨118, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch229Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052304183296
    3639620403434242832415734098704419858415648
    certificateBranch229 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
