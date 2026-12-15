/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateTable.Coverage3

/-! # Coverage certificate for the topology profiles -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert85 : Certificate 149 1467 991 :=
  (.reject ⟨119, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert85Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168107978850304
    3639107320859964862471088005140216339759104
    cert85 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert61 : Certificate 149 1467 991 :=
  .split ⟨26, of_decide_eq_true rfl⟩ cert62
    cert85

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert61Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168107911741440
    3639107320859964862471088005140216339759104
    cert61 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047101876335320701918168107911741440
    3639107320859964862471088005140216339759104
    535218225047101876335320701918168107978850304
    3639107320859964862471088005140216406867968
    ⟨26, of_decide_eq_true rfl⟩ cert62 cert85
    (by decide +kernel) cert62Checked cert85Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert33 : Certificate 149 1467 991 :=
  .split ⟨128, of_decide_eq_true rfl⟩ cert34
    cert61

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert33Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639107320859964862471088005140216339759104
    cert33 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639107320859964862471088005140216339759104
    535218225047101876335320701918168107911741440
    3639447603226885800934551379747648107970560
    ⟨128, of_decide_eq_true rfl⟩ cert34 cert61
    (by decide +kernel) cert34Checked cert61Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert86 : Certificate 149 1467 991 :=
  (.reject ⟨664, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert86Checked : Certificate.checkMask projection candidates clauses
    535217927300030820514165171465386605114556416
    3639064785564099745163155083314287368732672
    cert86 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert32 : Certificate 149 1467 991 :=
  .split ⟨125, of_decide_eq_true rfl⟩ cert33
    cert86

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert32Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639064785564099745163155083314287368732672
    cert32 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639064785564099745163155083314287368732672
    535217927300030820514165171465386605114556416
    3639107320859964862471088005140216339759104
    ⟨125, of_decide_eq_true rfl⟩ cert33 cert86
    (by decide +kernel) cert33Checked cert86Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert87 : Certificate 149 1467 991 :=
  (.reject ⟨350, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert87Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857275437048823562633216
    3639064785564099745163118189826139949629440
    cert87 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert31 : Certificate 149 1467 991 :=
  .split ⟨65, of_decide_eq_true rfl⟩ cert32
    cert87

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert31Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639064785564099745163118189826139949629440
    cert31 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639064785564099745163118189826139949629440
    535217884764734955396857275437048823562633216
    3639064785564099745163155083314287368732672
    ⟨65, of_decide_eq_true rfl⟩ cert32 cert87
    (by decide +kernel) cert32Checked cert87Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert88 : Certificate 149 1467 991 :=
  (.reject ⟨750, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert88Checked : Certificate.checkMask projection candidates clauses
    538005477914551283289549203327641721331777536
    851471635747771852471153405745094761381888
    cert88 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert30 : Certificate 149 1467 991 :=
  .split ⟨141, of_decide_eq_true rfl⟩ cert31
    cert88

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert30Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    851471635747771852471153405745094761381888
    cert30 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    851471635747771852471153405745094761381888
    538005477914551283289549203327641721331777536
    3639064785564099745163118189826139949629440
    ⟨141, of_decide_eq_true rfl⟩ cert31 cert88
    (by decide +kernel) cert31Checked cert88Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert89 : Certificate 149 1467 991 :=
  (.reject ⟨415, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert89Checked : Certificate.checkMask projection candidates clauses
    535217884764734955398066164363175305318236160
    851471635747771851262227586130465586675712
    cert89 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert29 : Certificate 149 1467 991 :=
  .split ⟨80, of_decide_eq_true rfl⟩ cert30
    cert89

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert29Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    851471635747771851262227586130465586675712
    cert29 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    851471635747771851262227586130465586675712
    535217884764734955398066164363175305318236160
    851471635747771852471153405745094761381888
    ⟨80, of_decide_eq_true rfl⟩ cert30 cert89
    (by decide +kernel) cert30Checked cert89Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert90 : Certificate 149 1467 991 :=
  (.reject ⟨747, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert90Checked : Certificate.checkMask projection candidates clauses
    535914783052189037370030229739580937440591872
    154573348293689878089236390110204289613824
    cert90 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert28 : Certificate 149 1467 991 :=
  .split ⟨139, of_decide_eq_true rfl⟩ cert29
    cert90

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert28Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    154573348293689878089236390110204289613824
    cert28 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    154573348293689878089236390110204289613824
    535914783052189037370030229739580937440591872
    851471635747771851262227586130465586675712
    ⟨139, of_decide_eq_true rfl⟩ cert29 cert90
    (by decide +kernel) cert29Checked cert90Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert91 : Certificate 149 1467 991 :=
  (.reject ⟨732, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert91Checked : Certificate.checkMask projection candidates clauses
    535304997050666715643503862443063208805662720
    67461062361929631442612490607671627481088
    cert91 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert27 : Certificate 149 1467 991 :=
  .split ⟨136, of_decide_eq_true rfl⟩ cert28
    cert91

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert27Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    67461062361929631442612490607671627481088
    cert27 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    67461062361929631442612490607671627481088
    535304997050666715643503862443063208805662720
    154573348293689878089236390110204289613824
    ⟨136, of_decide_eq_true rfl⟩ cert28 cert91
    (by decide +kernel) cert28Checked cert91Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert92 : Certificate 149 1467 991 :=
  (.reject ⟨620, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert92Checked : Certificate.checkMask projection candidates clauses
    535217884847811705133414480600048617411051520
    67460979285179894885370434119730359959552
    cert92 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert26 : Certificate 149 1467 991 :=
  .split ⟨116, of_decide_eq_true rfl⟩ cert27
    cert92

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert26Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    67460979285179894885370434119730359959552
    cert26 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    67460979285179894885370434119730359959552
    535217884847811705133414480600048617411051520
    67461062361929631442612490607671627481088
    ⟨116, of_decide_eq_true rfl⟩ cert27 cert92
    (by decide +kernel) cert27Checked cert92Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert93 : Certificate 149 1467 991 :=
  (.reject ⟨542, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert93Checked : Certificate.checkMask projection candidates clauses
    535217884764737490698057695002363669549940736
    67460979282644593684913975316736953548800
    cert93 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert25 : Certificate 149 1467 991 :=
  .split ⟨101, of_decide_eq_true rfl⟩ cert26
    cert93

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert25Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    67460979282644593684913975316736953548800
    cert25 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    67460979282644593684913975316736953548800
    535217884764737490698057695002363669549940736
    67460979285179894885370434119730359959552
    ⟨101, of_decide_eq_true rfl⟩ cert26 cert93
    (by decide +kernel) cert26Checked cert93Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert94 : Certificate 149 1467 991 :=
  (.reject ⟨728, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert94Checked : Certificate.checkMask projection candidates clauses
    535261440907700835520180550493311942474596352
    23904836316764470361602025565470622482432
    cert94 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert24 : Certificate 149 1467 991 :=
  .split ⟨135, of_decide_eq_true rfl⟩ cert25
    cert94

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert24Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    23904836316764470361602025565470622482432
    cert24 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    23904836316764470361602025565470622482432
    535261440907700835520180550493311942474596352
    67460979282644593684913975316736953548800
    ⟨135, of_decide_eq_true rfl⟩ cert25 cert94
    (by decide +kernel) cert25Checked cert94Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert95 : Certificate 149 1467 991 :=
  (.reject ⟨726, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert95Checked : Certificate.checkMask projection candidates clauses
    535239662836217895458518894518436309309063168
    2126764833824408699946050689837456949248
    cert95 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert23 : Certificate 149 1467 991 :=
  .split ⟨134, of_decide_eq_true rfl⟩ cert24
    cert95

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert23Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    2126764833824408699946050689837456949248
    cert23 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    2126764833824408699946050689837456949248
    535239662836217895458518894518436309309063168
    23904836316764470361602025565470622482432
    ⟨134, of_decide_eq_true rfl⟩ cert24 cert95
    (by decide +kernel) cert24Checked cert95Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert96 : Certificate 149 1467 991 :=
  (.reject ⟨550, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert96Checked : Certificate.checkMask projection candidates clauses
    535217884764775520216064541884408570646102016
    2126764793259589492642709841942954377216
    cert96 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert22 : Certificate 149 1467 991 :=
  .split ⟨105, of_decide_eq_true rfl⟩ cert23
    cert96

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert22Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    2126764793259589492642709841942954377216
    cert22 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    2126764793259589492642709841942954377216
    535217884764775520216064541884408570646102016
    2126764833824408699946050689837456949248
    ⟨105, of_decide_eq_true rfl⟩ cert23 cert96
    (by decide +kernel) cert23Checked cert96Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert97 : Certificate 149 1467 991 :=
  (.reject ⟨112, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert97Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676160307200
    2126764793259589492642709841942937600000
    cert97 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert21 : Certificate 149 1467 991 :=
  .split ⟨24, of_decide_eq_true rfl⟩ cert22
    cert97

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert21Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    2126764793259589492642709841942937600000
    cert21 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    2126764793259589492642709841942937600000
    535217884764734955396857238543560676160307200
    2126764793259589492642709841942954377216
    ⟨24, of_decide_eq_true rfl⟩ cert22 cert97
    (by decide +kernel) cert22Checked cert97Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert98 : Certificate 149 1467 991 :=
  (.reject ⟨467, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert98Checked : Certificate.checkMask projection candidates clauses
    535217884764734956634797277828940951042654208
    2126764793258351552603424461668038475776
    cert98 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert20 : Certificate 149 1467 991 :=
  .split ⟨90, of_decide_eq_true rfl⟩ cert21
    cert98

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert20Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    2126764793258351552603424461668038475776
    cert20 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    2126764793258351552603424461668038475776
    535217884764734956634797277828940951042654208
    2126764793259589492642709841942937600000
    ⟨90, of_decide_eq_true rfl⟩ cert21 cert98
    (by decide +kernel) cert21Checked cert98Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert99 : Certificate 149 1467 991 :=
  (.reject ⟨436, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert99Checked : Certificate.checkMask projection candidates clauses
    535217884764734955406528645100477709541179392
    2126764793258341881196867544634640826368
    cert99 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert19 : Certificate 149 1467 991 :=
  .split ⟨83, of_decide_eq_true rfl⟩ cert20
    cert99

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert19Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    2126764793258341881196867544634640826368
    cert19 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    2126764793258341881196867544634640826368
    535217884764734955406528645100477709541179392
    2126764793258351552603424461668038475776
    ⟨83, of_decide_eq_true rfl⟩ cert20 cert99
    (by decide +kernel) cert20Checked cert99Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert100 : Certificate 149 1467 991 :=
  (.reject ⟨227, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert100Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543565074190041088
    2126764793258341881196867540236594315264
    cert100 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert18 : Certificate 149 1467 991 :=
  .split ⟨42, of_decide_eq_true rfl⟩ cert19
    cert100

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert18Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    2126764793258341881196867540236594315264
    cert18 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    2126764793258341881196867540236594315264
    535217884764734955396857238543565074190041088
    2126764793258341881196867544634640826368
    ⟨42, of_decide_eq_true rfl⟩ cert19 cert100
    (by decide +kernel) cert19Checked cert100Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert101 : Certificate 149 1467 991 :=
  (.reject ⟨718, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert101Checked : Certificate.checkMask projection candidates clauses
    535219245894202639150711092041990403216375808
    765635325574588027343369110509521469440
    cert101 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert17 : Certificate 149 1467 991 :=
  .split ⟨130, of_decide_eq_true rfl⟩ cert18
    cert101

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert17Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    765635325574588027343369110509521469440
    cert17 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    765635325574588027343369110509521469440
    535219245894202639150711092041990403216375808
    2126764793258341881196867540236594315264
    ⟨130, of_decide_eq_true rfl⟩ cert18 cert101
    (by decide +kernel) cert18Checked cert101Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert102 : Certificate 149 1467 991 :=
  (.reject ⟨346, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert102Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857247766932712998305792
    765635325574588027334145738472666693632
    cert102 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert16 : Certificate 149 1467 991 :=
  .split ⟨63, of_decide_eq_true rfl⟩ cert17
    cert102

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert16Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    765635325574588027334145738472666693632
    cert16 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    765635325574588027334145738472666693632
    535217884764734955396857247766932712998305792
    765635325574588027343369110509521469440
    ⟨63, of_decide_eq_true rfl⟩ cert17 cert102
    (by decide +kernel) cert17Checked cert102Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert105 : Certificate 149 1467 991 :=
  (.reject ⟨708, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert105Checked : Certificate.checkMask projection candidates clauses
    535218565329468797273784165292775539679952896
    85070591732711100407396532405223292944
    cert105 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert107 : Certificate 149 1467 991 :=
  (.reject ⟨235, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert107Checked : Certificate.checkMask projection candidates clauses
    535218565329468797273784165292784335772975104
    425352958653649563870771131040898482192
    cert107 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert109 : Certificate 149 1467 991 :=
  (.reject ⟨709, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert109Checked : Certificate.checkMask projection candidates clauses
    535218905611835718212247628667391767541186560
    85070596803313501320314129595943092240
    cert109 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert111 : Certificate 149 1467 991 :=
  (.reject ⟨710, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert111Checked : Certificate.checkMask projection candidates clauses
    535218905611840788814648541584997754354008064
    255211775193180332139083827325014376464
    cert111 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert116 : Certificate 149 1467 991 :=
  (.reject ⟨714, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert116Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880273272301470238113792
    85071240769818417408424042510847844880
    cert116 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
