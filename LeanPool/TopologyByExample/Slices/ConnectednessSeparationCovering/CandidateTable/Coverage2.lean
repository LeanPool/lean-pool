/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateTable.Coverage1

/-! # Coverage certificate for the topology profiles -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch35 : Certificate 149 1467 991 :=
  .split ⟨102, of_decide_eq_true rfl⟩ certificateBranch36
    certificateBranch37

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch35Checked : Certificate.checkMask projection candidates clauses
    535217884764816085035271845225256465282891776
    92842601197475687465098600442887914399991856
    certificateBranch35 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764816085035271845225256465282891776
    92842601197475687465098600442887914399991856
    535217884764821155637672758142862452095713280
    92842601197480758067499513360493901212813360
    ⟨102, of_decide_eq_true rfl⟩ certificateBranch36 certificateBranch37
    (by decide +kernel) certificateBranch36Checked certificateBranch37Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch44 : Certificate 149 1467 991 :=
  (.reject ⟨13, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch44Checked : Certificate.checkMask projection candidates clauses
    535217884764816085035271845225256465282891792
    92842601197475687465098600442887914399991840
    certificateBranch44 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch34 : Certificate 149 1467 991 :=
  .split ⟨4, of_decide_eq_true rfl⟩ certificateBranch35
    certificateBranch44

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch34Checked : Certificate.checkMask projection candidates clauses
    535217884764816085035271845225256465282891776
    92842601197475687465098600442887914399991840
    certificateBranch34 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764816085035271845225256465282891776
    92842601197475687465098600442887914399991840
    535217884764816085035271845225256465282891792
    92842601197475687465098600442887914399991856
    ⟨4, of_decide_eq_true rfl⟩ certificateBranch35 certificateBranch44
    (by decide +kernel) certificateBranch35Checked certificateBranch44Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch45 : Certificate 149 1467 991 :=
  (.reject ⟨518, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch45Checked : Certificate.checkMask projection candidates clauses
    535217884764816164263434359489594058826842112
    92842601197475608236936086178550320856041504
    certificateBranch45 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch33 : Certificate 149 1467 991 :=
  .split ⟨96, of_decide_eq_true rfl⟩ certificateBranch34
    certificateBranch45

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch33Checked : Certificate.checkMask projection candidates clauses
    535217884764816085035271845225256465282891776
    92842601197475608236936086178550320856041504
    certificateBranch33 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764816085035271845225256465282891776
    92842601197475608236936086178550320856041504
    535217884764816164263434359489594058826842112
    92842601197475687465098600442887914399991840
    ⟨96, of_decide_eq_true rfl⟩ certificateBranch34 certificateBranch45
    (by decide +kernel) certificateBranch34Checked certificateBranch45Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch46 : Certificate 149 1467 991 :=
  (.reject ⟨358, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch46Checked : Certificate.checkMask projection candidates clauses
    535217884764816085035276567591739334928105472
    92842601197475608236931363812067451210827808
    certificateBranch46 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch32 : Certificate 149 1467 991 :=
  .split ⟨72, of_decide_eq_true rfl⟩ certificateBranch33
    certificateBranch46

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch32Checked : Certificate.checkMask projection candidates clauses
    535217884764816085035271845225256465282891776
    92842601197475608236931363812067451210827808
    certificateBranch32 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764816085035271845225256465282891776
    92842601197475608236931363812067451210827808
    535217884764816085035276567591739334928105472
    92842601197475608236936086178550320856041504
    ⟨72, of_decide_eq_true rfl⟩ certificateBranch33 certificateBranch46
    (by decide +kernel) certificateBranch33Checked certificateBranch46Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch47 : Certificate 149 1467 991 :=
  (.reject ⟨300, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch47Checked : Certificate.checkMask projection candidates clauses
    535217884764816085035271845226382365189734400
    92842601197475608236931363810941551303985184
    certificateBranch47 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch31 : Certificate 149 1467 991 :=
  .split ⟨50, of_decide_eq_true rfl⟩ certificateBranch32
    certificateBranch47

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch31Checked : Certificate.checkMask projection candidates clauses
    535217884764816085035271845225256465282891776
    92842601197475608236931363810941551303985184
    certificateBranch31 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764816085035271845225256465282891776
    92842601197475608236931363810941551303985184
    535217884764816085035271845226382365189734400
    92842601197475608236931363812067451210827808
    ⟨50, of_decide_eq_true rfl⟩ certificateBranch32 certificateBranch47
    (by decide +kernel) certificateBranch32Checked certificateBranch47Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch48 : Certificate 149 1467 991 :=
  (.reject ⟨389, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch48Checked : Certificate.checkMask projection candidates clauses
    535217884764816085035574076680160122576568320
    92842601197475608236629132356037894010308640
    certificateBranch48 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert49 : Certificate 149 1467 991 :=
  .split ⟨78, of_decide_eq_true rfl⟩ certificateBranch31
    certificateBranch48

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert49Checked : Certificate.checkMask projection candidates clauses
    535217884764816085035271845225256465282891776
    92842601197475608236629132356037894010308640
    cert49 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764816085035271845225256465282891776
    92842601197475608236629132356037894010308640
    535217884764816085035574076680160122576568320
    92842601197475608236931363810941551303985184
    ⟨78, of_decide_eq_true rfl⟩ certificateBranch31 certificateBranch48
    (by decide +kernel) certificateBranch31Checked certificateBranch48Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert47 : Certificate 149 1467 991 :=
  .split ⟨106, of_decide_eq_true rfl⟩ cert48
    cert49

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert47Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676277747712
    92842601197475608236629132356037894010308640
    cert47 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676277747712
    92842601197475608236629132356037894010308640
    535217884764816085035271845225256465282891776
    92842601197556737875043739037733683015452704
    ⟨106, of_decide_eq_true rfl⟩ cert48 cert49
    (by decide +kernel) cert48Checked cert49Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert50 : Certificate 149 1467 991 :=
  (.reject ⟨146, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert50Checked : Certificate.checkMask projection candidates clauses
    624420865558857447963000111634154122301669376
    3639620403353115670486259265444447986386976
    cert50 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert46 : Certificate 149 1467 991 :=
  .split ⟨146, of_decide_eq_true rfl⟩ cert47
    cert50

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert46Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676277747712
    3639620403353115670486259265444447986386976
    cert46 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676277747712
    3639620403353115670486259265444447986386976
    624420865558857447963000111634154122301669376
    92842601197475608236629132356037894010308640
    ⟨146, of_decide_eq_true rfl⟩ cert47 cert50
    (by decide +kernel) cert47Checked cert50Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert51 : Certificate 149 1467 991 :=
  (.reject ⟨128, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert51Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543842151254458368
    3639620403353115670486259265162973009676320
    cert51 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert45 : Certificate 149 1467 991 :=
  .split ⟨48, of_decide_eq_true rfl⟩ cert46
    cert51

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert45Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676277747712
    3639620403353115670486259265162973009676320
    cert45 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676277747712
    3639620403353115670486259265162973009676320
    535217884764734955396857238543842151254458368
    3639620403353115670486259265444447986386976
    ⟨48, of_decide_eq_true rfl⟩ cert46 cert51
    (by decide +kernel) cert46Checked cert51Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert43 : Certificate 149 1467 991 :=
  .split ⟨27, of_decide_eq_true rfl⟩ cert44
    cert45

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert43Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639620403353115670486259265162973009676320
    cert43 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639620403353115670486259265162973009676320
    535217884764734955396857238543560676277747712
    3639620403353115670486259265162973143894048
    ⟨27, of_decide_eq_true rfl⟩ cert44 cert45
    (by decide +kernel) cert44Checked cert45Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert52 : Certificate 149 1467 991 :=
  (.reject ⟨696, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert52Checked : Certificate.checkMask projection candidates clauses
    535218054905918415866088970230864392027635712
    3639450262169655201254527577859257125570592
    cert52 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert42 : Certificate 149 1467 991 :=
  .split ⟨127, of_decide_eq_true rfl⟩ cert43
    cert52

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert42Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639450262169655201254527577859257125570592
    cert42 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639450262169655201254527577859257125570592
    535218054905918415866088970230864392027635712
    3639620403353115670486259265162973009676320
    ⟨127, of_decide_eq_true rfl⟩ cert43 cert52
    (by decide +kernel) cert43Checked cert52Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert53 : Certificate 149 1467 991 :=
  (.reject ⟨650, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert53Checked : Certificate.checkMask projection candidates clauses
    535217887423190946966688984351174796704219136
    3639447603713663631422781770245136564881440
    cert53 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert41 : Certificate 149 1467 991 :=
  .split ⟨121, of_decide_eq_true rfl⟩ cert42
    cert53

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert41Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639447603713663631422781770245136564881440
    cert41 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639447603713663631422781770245136564881440
    535217887423190946966688984351174796704219136
    3639450262169655201254527577859257125570592
    ⟨121, of_decide_eq_true rfl⟩ cert42 cert53
    (by decide +kernel) cert42Checked cert53Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert54 : Certificate 149 1467 991 :=
  (.reject ⟨307, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert54Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238548064275770900480
    3639447603713663631422781765741536937510944
    cert54 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert40 : Certificate 149 1467 991 :=
  .split ⟨52, of_decide_eq_true rfl⟩ cert41
    cert54

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert40Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639447603713663631422781765741536937510944
    cert40 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639447603713663631422781765741536937510944
    535217884764734955396857238548064275770900480
    3639447603713663631422781770245136564881440
    ⟨52, of_decide_eq_true rfl⟩ cert41 cert54
    (by decide +kernel) cert41Checked cert54Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert55 : Certificate 149 1467 991 :=
  (.reject ⟨21, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert55Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143530016
    3639447603713663631422781765741536937510912
    cert55 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert39 : Certificate 149 1467 991 :=
  .split ⟨5, of_decide_eq_true rfl⟩ cert40
    cert55

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert39Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639447603713663631422781765741536937510912
    cert39 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639447603713663631422781765741536937510912
    535217884764734955396857238543560676143530016
    3639447603713663631422781765741536937510944
    ⟨5, of_decide_eq_true rfl⟩ cert40 cert55
    (by decide +kernel) cert40Checked cert55Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert56 : Certificate 149 1467 991 :=
  (.reject ⟨576, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert56Checked : Certificate.checkMask projection candidates clauses
    535217884765059473950515665270343832164106240
    3639447603389145077764355038958380916934656
    cert56 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert38 : Certificate 149 1467 991 :=
  .split ⟨108, of_decide_eq_true rfl⟩ cert39
    cert56

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert38Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639447603389145077764355038958380916934656
    cert38 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639447603389145077764355038958380916934656
    535217884765059473950515665270343832164106240
    3639447603713663631422781765741536937510912
    ⟨108, of_decide_eq_true rfl⟩ cert39 cert56
    (by decide +kernel) cert39Checked cert56Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert57 : Certificate 149 1467 991 :=
  (.reject ⟨571, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert57Checked : Certificate.checkMask projection candidates clauses
    535217884764897214673686451906952254153818112
    3639447603226885800935141675566802906646528
    cert57 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert37 : Certificate 149 1467 991 :=
  .split ⟨107, of_decide_eq_true rfl⟩ cert38
    cert57

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert37Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639447603226885800935141675566802906646528
    cert37 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639447603226885800935141675566802906646528
    535217884764897214673686451906952254153818112
    3639447603389145077764355038958380916934656
    ⟨107, of_decide_eq_true rfl⟩ cert38 cert57
    (by decide +kernel) cert38Checked cert57Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert58 : Certificate 149 1467 991 :=
  (.reject ⟨266, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert58Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857828839371034849181696
    3639447603226885800934551379756444200994816
    cert58 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert36 : Certificate 149 1467 991 :=
  .split ⟨69, of_decide_eq_true rfl⟩ cert37
    cert58

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert36Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639447603226885800934551379756444200994816
    cert36 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639447603226885800934551379756444200994816
    535217884764734955396857828839371034849181696
    3639447603226885800935141675566802906646528
    ⟨69, of_decide_eq_true rfl⟩ cert37 cert58
    (by decide +kernel) cert37Checked cert58Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert59 : Certificate 149 1467 991 :=
  (.reject ⟨235, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert59Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543569472236552192
    3639447603226885800934551379747648107972608
    cert59 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert35 : Certificate 149 1467 991 :=
  .split ⟨43, of_decide_eq_true rfl⟩ cert36
    cert59

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert35Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639447603226885800934551379747648107972608
    cert35 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639447603226885800934551379747648107972608
    535217884764734955396857238543569472236552192
    3639447603226885800934551379756444200994816
    ⟨43, of_decide_eq_true rfl⟩ cert36 cert59
    (by decide +kernel) cert36Checked cert59Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert60 : Certificate 149 1467 991 :=
  (.reject ⟨43, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert60Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143532032
    3639447603226885800934551379747648107970560
    cert60 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert34 : Certificate 149 1467 991 :=
  .split ⟨11, of_decide_eq_true rfl⟩ cert35
    cert60

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert34Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639447603226885800934551379747648107970560
    cert34 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639447603226885800934551379747648107970560
    535217884764734955396857238543560676143532032
    3639447603226885800934551379747648107972608
    ⟨11, of_decide_eq_true rfl⟩ cert35 cert60
    (by decide +kernel) cert35Checked cert60Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert73 : Certificate 149 1467 991 :=
  (.split ⟨2, of_decide_eq_true rfl⟩
    (.split ⟨11, of_decide_eq_true rfl⟩
      (.split ⟨29, of_decide_eq_true rfl⟩
        (.split ⟨69, of_decide_eq_true rfl⟩
          (.split ⟨61, of_decide_eq_true rfl⟩
            (.split ⟨98, of_decide_eq_true rfl⟩
              (.split ⟨7, of_decide_eq_true rfl⟩
                (.split ⟨104, of_decide_eq_true rfl⟩
                  (.split ⟨120, of_decide_eq_true rfl⟩
                    (.split ⟨123, of_decide_eq_true rfl⟩
                      (.split ⟨78, of_decide_eq_true rfl⟩
                        (.split ⟨72, of_decide_eq_true rfl⟩
                          (.split ⟨138, of_decide_eq_true rfl⟩
                            (.split ⟨97, of_decide_eq_true rfl⟩
                              (.split ⟨74, of_decide_eq_true rfl⟩
                                (.split ⟨92, of_decide_eq_true rfl⟩
                                  (.split ⟨25, of_decide_eq_true rfl⟩
                                    (.split ⟨64, of_decide_eq_true rfl⟩
                                      (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨477, of_decide_eq_true rfl⟩)
                                        (.accept ⟨485, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨478, of_decide_eq_true rfl⟩)
                                        (.accept ⟨486, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨493, of_decide_eq_true rfl⟩)
                                        (.accept ⟨501, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨494, of_decide_eq_true rfl⟩)
                                        (.accept ⟨502, of_decide_eq_true rfl⟩)))))
                                      (.reject ⟨348, of_decide_eq_true rfl⟩))
                                    (.reject ⟨115, of_decide_eq_true rfl⟩))
                                  (.split ⟨40, of_decide_eq_true rfl⟩
                                    (.split ⟨41, of_decide_eq_true rfl⟩
                                      (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨625, of_decide_eq_true rfl⟩)
                                        (.accept ⟨633, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨726, of_decide_eq_true rfl⟩)
                                        (.accept ⟨734, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨641, of_decide_eq_true rfl⟩)
                                        (.accept ⟨649, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨738, of_decide_eq_true rfl⟩)
                                        (.accept ⟨746, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨347, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                      (.reject ⟨199, of_decide_eq_true rfl⟩))
                                    (.split ⟨41, of_decide_eq_true rfl⟩
                                      (.reject ⟨490, of_decide_eq_true rfl⟩)
                                      (.split ⟨82, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨111, of_decide_eq_true rfl⟩
                                        (.split ⟨48, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨626, of_decide_eq_true rfl⟩)
                                        (.accept ⟨634, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨727, of_decide_eq_true rfl⟩)
                                        (.accept ⟨735, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨642, of_decide_eq_true rfl⟩)
                                        (.accept ⟨650, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨739, of_decide_eq_true rfl⟩)
                                        (.accept ⟨747, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨622, of_decide_eq_true rfl⟩))
                                        (.reject ⟨294, of_decide_eq_true rfl⟩))
                                        (.reject ⟨594, of_decide_eq_true rfl⟩))
                                        (.reject ⟨362, of_decide_eq_true rfl⟩))
                                        (.reject ⟨177, of_decide_eq_true rfl⟩))
                                        (.reject ⟨423, of_decide_eq_true rfl⟩)))))
                                (.reject ⟨366, of_decide_eq_true rfl⟩))
                              (.split ⟨39, of_decide_eq_true rfl⟩
                                (.split ⟨94, of_decide_eq_true rfl⟩
                                  (.split ⟨41, of_decide_eq_true rfl⟩
                                    (.reject ⟨524, of_decide_eq_true rfl⟩)
                                    (.split ⟨40, of_decide_eq_true rfl⟩
                                      (.reject ⟨199, of_decide_eq_true rfl⟩)
                                      (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.reject ⟨525, of_decide_eq_true rfl⟩)
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨479, of_decide_eq_true rfl⟩)
                                        (.accept ⟨487, of_decide_eq_true rfl⟩))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨495, of_decide_eq_true rfl⟩)
                                        (.accept ⟨503, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨627, of_decide_eq_true rfl⟩)
                                        (.accept ⟨635, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨728, of_decide_eq_true rfl⟩)
                                        (.accept ⟨736, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨643, of_decide_eq_true rfl⟩)
                                        (.accept ⟨651, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨740, of_decide_eq_true rfl⟩)
                                        (.accept ⟨748, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩)))))
                                  (.reject ⟨506, of_decide_eq_true rfl⟩))
                                (.reject ⟨523, of_decide_eq_true rfl⟩)))
                            (.reject ⟨742, of_decide_eq_true rfl⟩))
                          (.reject ⟨358, of_decide_eq_true rfl⟩))
                        (.reject ⟨384, of_decide_eq_true rfl⟩))
                      (.reject ⟨659, of_decide_eq_true rfl⟩))
                    (.reject ⟨639, of_decide_eq_true rfl⟩))
                  (.reject ⟨546, of_decide_eq_true rfl⟩))
                (.reject ⟨28, of_decide_eq_true rfl⟩))
              (.reject ⟨532, of_decide_eq_true rfl⟩))
            (.reject ⟨341, of_decide_eq_true rfl⟩))
          (.reject ⟨266, of_decide_eq_true rfl⟩))
        (.reject ⟨151, of_decide_eq_true rfl⟩))
      (.reject ⟨37, of_decide_eq_true rfl⟩))
    (.reject ⟨0, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert73Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168107911741440
    92842093432305793188051513156251183503904808
    cert73 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch52 : Certificate 149 1467 991 :=
  (.split ⟨38, of_decide_eq_true rfl⟩
    (.split ⟨17, of_decide_eq_true rfl⟩
      (.split ⟨78, of_decide_eq_true rfl⟩
        (.split ⟨50, of_decide_eq_true rfl⟩
          (.split ⟨72, of_decide_eq_true rfl⟩
            (.split ⟨96, of_decide_eq_true rfl⟩
              (.split ⟨4, of_decide_eq_true rfl⟩
                (.split ⟨138, of_decide_eq_true rfl⟩
                  (.split ⟨97, of_decide_eq_true rfl⟩
                    (.split ⟨74, of_decide_eq_true rfl⟩
                      (.split ⟨98, of_decide_eq_true rfl⟩
                        (.split ⟨7, of_decide_eq_true rfl⟩
                          (.split ⟨87, of_decide_eq_true rfl⟩
                            (.split ⟨29, of_decide_eq_true rfl⟩
                              (.split ⟨84, of_decide_eq_true rfl⟩
                                (.split ⟨120, of_decide_eq_true rfl⟩
                                  (.split ⟨92, of_decide_eq_true rfl⟩
                                    (.split ⟨25, of_decide_eq_true rfl⟩
                                      (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨505, of_decide_eq_true rfl⟩)
                                        (.accept ⟨531, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨506, of_decide_eq_true rfl⟩)
                                        (.accept ⟨532, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                      (.reject ⟨115, of_decide_eq_true rfl⟩))
                                    (.split ⟨40, of_decide_eq_true rfl⟩
                                      (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨653, of_decide_eq_true rfl⟩)
                                        (.accept ⟨662, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨750, of_decide_eq_true rfl⟩)
                                        (.accept ⟨757, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨347, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                      (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨490, of_decide_eq_true rfl⟩)
                                        (.split ⟨82, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨111, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨654, of_decide_eq_true rfl⟩)
                                        (.accept ⟨663, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨751, of_decide_eq_true rfl⟩)
                                        (.accept ⟨758, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨622, of_decide_eq_true rfl⟩))
                                        (.reject ⟨594, of_decide_eq_true rfl⟩))
                                        (.reject ⟨362, of_decide_eq_true rfl⟩))
                                        (.reject ⟨423, of_decide_eq_true rfl⟩)))))
                                  (.reject ⟨642, of_decide_eq_true rfl⟩))
                                (.reject ⟨439, of_decide_eq_true rfl⟩))
                              (.reject ⟨153, of_decide_eq_true rfl⟩))
                            (.reject ⟨138, of_decide_eq_true rfl⟩))
                          (.reject ⟨28, of_decide_eq_true rfl⟩))
                        (.split ⟨92, of_decide_eq_true rfl⟩
                          (.split ⟨25, of_decide_eq_true rfl⟩
                            (.split ⟨64, of_decide_eq_true rfl⟩
                              (.split ⟨40, of_decide_eq_true rfl⟩
                                (.split ⟨41, of_decide_eq_true rfl⟩
                                  (.split ⟨39, of_decide_eq_true rfl⟩
                                    (.split ⟨89, of_decide_eq_true rfl⟩
                                      (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨543, of_decide_eq_true rfl⟩)
                                        (.accept ⟨555, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨593, of_decide_eq_true rfl⟩)
                                        (.accept ⟨601, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨567, of_decide_eq_true rfl⟩)
                                        (.accept ⟨585, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨609, of_decide_eq_true rfl⟩)
                                        (.accept ⟨617, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                      (.reject ⟨459, of_decide_eq_true rfl⟩))
                                    (.reject ⟨192, of_decide_eq_true rfl⟩))
                                  (.reject ⟨199, of_decide_eq_true rfl⟩))
                                (.split ⟨87, of_decide_eq_true rfl⟩
                                  (.split ⟨84, of_decide_eq_true rfl⟩
                                    (.split ⟨7, of_decide_eq_true rfl⟩
                                      (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨544, of_decide_eq_true rfl⟩)
                                        (.accept ⟨556, of_decide_eq_true rfl⟩))
                                      (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨594, of_decide_eq_true rfl⟩)
                                        (.accept ⟨602, of_decide_eq_true rfl⟩)))
                                    (.reject ⟨439, of_decide_eq_true rfl⟩))
                                  (.split ⟨86, of_decide_eq_true rfl⟩
                                    (.reject ⟨455, of_decide_eq_true rfl⟩)
                                    (.split ⟨7, of_decide_eq_true rfl⟩
                                      (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨568, of_decide_eq_true rfl⟩)
                                        (.accept ⟨586, of_decide_eq_true rfl⟩))
                                      (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨610, of_decide_eq_true rfl⟩)
                                        (.accept ⟨618, of_decide_eq_true rfl⟩))))))
                              (.reject ⟨348, of_decide_eq_true rfl⟩))
                            (.reject ⟨115, of_decide_eq_true rfl⟩))
                          (.split ⟨40, of_decide_eq_true rfl⟩
                            (.split ⟨41, of_decide_eq_true rfl⟩
                              (.split ⟨39, of_decide_eq_true rfl⟩
                                (.split ⟨64, of_decide_eq_true rfl⟩
                                  (.split ⟨89, of_decide_eq_true rfl⟩
                                    (.split ⟨94, of_decide_eq_true rfl⟩
                                      (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨666, of_decide_eq_true rfl⟩)
                                        (.accept ⟨678, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨698, of_decide_eq_true rfl⟩)
                                        (.accept ⟨705, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨761, of_decide_eq_true rfl⟩)
                                        (.accept ⟨773, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨792, of_decide_eq_true rfl⟩)
                                        (.accept ⟨799, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨688, of_decide_eq_true rfl⟩)
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨712, of_decide_eq_true rfl⟩)
                                        (.accept ⟨719, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨780, of_decide_eq_true rfl⟩)
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨806, of_decide_eq_true rfl⟩)
                                        (.accept ⟨813, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                      (.reject ⟨506, of_decide_eq_true rfl⟩))
                                    (.reject ⟨459, of_decide_eq_true rfl⟩))
                                  (.reject ⟨347, of_decide_eq_true rfl⟩))
                                (.reject ⟨192, of_decide_eq_true rfl⟩))
                              (.reject ⟨199, of_decide_eq_true rfl⟩))
                            (.split ⟨41, of_decide_eq_true rfl⟩
                              (.reject ⟨490, of_decide_eq_true rfl⟩)
                              (.split ⟨82, of_decide_eq_true rfl⟩
                                (.split ⟨73, of_decide_eq_true rfl⟩
                                  (.split ⟨111, of_decide_eq_true rfl⟩
                                    (.split ⟨117, of_decide_eq_true rfl⟩
                                      (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨667, of_decide_eq_true rfl⟩)
                                        (.accept ⟨679, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨699, of_decide_eq_true rfl⟩)
                                        (.accept ⟨706, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨762, of_decide_eq_true rfl⟩)
                                        (.accept ⟨774, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨793, of_decide_eq_true rfl⟩)
                                        (.accept ⟨800, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨689, of_decide_eq_true rfl⟩)
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨713, of_decide_eq_true rfl⟩)
                                        (.accept ⟨720, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨781, of_decide_eq_true rfl⟩)
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨807, of_decide_eq_true rfl⟩)
                                        (.accept ⟨814, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                      (.reject ⟨622, of_decide_eq_true rfl⟩))
                                    (.reject ⟨594, of_decide_eq_true rfl⟩))
                                  (.reject ⟨362, of_decide_eq_true rfl⟩))
                                (.reject ⟨423, of_decide_eq_true rfl⟩))))))
                      (.reject ⟨366, of_decide_eq_true rfl⟩))
                    (.split ⟨39, of_decide_eq_true rfl⟩
                      (.split ⟨94, of_decide_eq_true rfl⟩
                        (.split ⟨41, of_decide_eq_true rfl⟩
                          (.reject ⟨524, of_decide_eq_true rfl⟩)
                          (.split ⟨40, of_decide_eq_true rfl⟩
                            (.reject ⟨199, of_decide_eq_true rfl⟩)
                            (.split ⟨89, of_decide_eq_true rfl⟩
                              (.reject ⟨525, of_decide_eq_true rfl⟩)
                              (.split ⟨115, of_decide_eq_true rfl⟩
                                (.split ⟨98, of_decide_eq_true rfl⟩
                                  (.split ⟨7, of_decide_eq_true rfl⟩
                                    (.split ⟨87, of_decide_eq_true rfl⟩
                                      (.split ⟨29, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨120, of_decide_eq_true rfl⟩
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨507, of_decide_eq_true rfl⟩)
                                        (.accept ⟨533, of_decide_eq_true rfl⟩))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨655, of_decide_eq_true rfl⟩)
                                        (.accept ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨752, of_decide_eq_true rfl⟩)
                                        (.accept ⟨759, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨642, of_decide_eq_true rfl⟩))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨153, of_decide_eq_true rfl⟩))
                                      (.reject ⟨138, of_decide_eq_true rfl⟩))
                                    (.reject ⟨28, of_decide_eq_true rfl⟩))
                                  (.split ⟨92, of_decide_eq_true rfl⟩
                                    (.split ⟨25, of_decide_eq_true rfl⟩
                                      (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨545, of_decide_eq_true rfl⟩)
                                        (.accept ⟨557, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨595, of_decide_eq_true rfl⟩)
                                        (.accept ⟨603, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨569, of_decide_eq_true rfl⟩)
                                        (.accept ⟨587, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨611, of_decide_eq_true rfl⟩)
                                        (.accept ⟨619, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                      (.reject ⟨115, of_decide_eq_true rfl⟩))
                                    (.split ⟨64, of_decide_eq_true rfl⟩
                                      (.reject ⟨493, of_decide_eq_true rfl⟩)
                                      (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨668, of_decide_eq_true rfl⟩)
                                        (.accept ⟨680, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨700, of_decide_eq_true rfl⟩)
                                        (.accept ⟨707, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨763, of_decide_eq_true rfl⟩)
                                        (.accept ⟨775, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨794, of_decide_eq_true rfl⟩)
                                        (.accept ⟨801, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨690, of_decide_eq_true rfl⟩)
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨714, of_decide_eq_true rfl⟩)
                                        (.accept ⟨721, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨782, of_decide_eq_true rfl⟩)
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨808, of_decide_eq_true rfl⟩)
                                        (.accept ⟨815, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))))))
                                (.reject ⟨616, of_decide_eq_true rfl⟩)))))
                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                      (.reject ⟨523, of_decide_eq_true rfl⟩)))
                  (.reject ⟨743, of_decide_eq_true rfl⟩))
                (.reject ⟨13, of_decide_eq_true rfl⟩))
              (.reject ⟨511, of_decide_eq_true rfl⟩))
            (.reject ⟨358, of_decide_eq_true rfl⟩))
          (.reject ⟨300, of_decide_eq_true rfl⟩))
        (.reject ⟨384, of_decide_eq_true rfl⟩))
      (.reject ⟨131, of_decide_eq_true rfl⟩))
    (.reject ⟨123, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch52Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168108045959168
    92842104066129759467379086682799499294808104
    certificateBranch52 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch53 : Certificate 149 1467 991 :=
  (.split ⟨51, of_decide_eq_true rfl⟩
    (.reject ⟨660, of_decide_eq_true rfl⟩)
    (.split ⟨100, of_decide_eq_true rfl⟩
      (.reject ⟨661, of_decide_eq_true rfl⟩)
      (.split ⟨92, of_decide_eq_true rfl⟩
        (.split ⟨25, of_decide_eq_true rfl⟩
          (.split ⟨64, of_decide_eq_true rfl⟩
            (.split ⟨72, of_decide_eq_true rfl⟩
              (.split ⟨138, of_decide_eq_true rfl⟩
                (.split ⟨98, of_decide_eq_true rfl⟩
                  (.split ⟨7, of_decide_eq_true rfl⟩
                    (.split ⟨87, of_decide_eq_true rfl⟩
                      (.split ⟨4, of_decide_eq_true rfl⟩
                        (.split ⟨29, of_decide_eq_true rfl⟩
                          (.split ⟨84, of_decide_eq_true rfl⟩
                            (.split ⟨120, of_decide_eq_true rfl⟩
                              (.split ⟨97, of_decide_eq_true rfl⟩
                                (.split ⟨74, of_decide_eq_true rfl⟩
                                  (.split ⟨40, of_decide_eq_true rfl⟩
                                    (.split ⟨41, of_decide_eq_true rfl⟩
                                      (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨512, of_decide_eq_true rfl⟩)
                                        (.accept ⟨535, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                      (.reject ⟨199, of_decide_eq_true rfl⟩))
                                    (.split ⟨86, of_decide_eq_true rfl⟩
                                      (.accept ⟨513, of_decide_eq_true rfl⟩)
                                      (.accept ⟨536, of_decide_eq_true rfl⟩)))
                                  (.reject ⟨366, of_decide_eq_true rfl⟩))
                                (.split ⟨39, of_decide_eq_true rfl⟩
                                  (.split ⟨94, of_decide_eq_true rfl⟩
                                    (.split ⟨41, of_decide_eq_true rfl⟩
                                      (.reject ⟨524, of_decide_eq_true rfl⟩)
                                      (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.reject ⟨525, of_decide_eq_true rfl⟩)
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨514, of_decide_eq_true rfl⟩)
                                        (.accept ⟨537, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨198, of_decide_eq_true rfl⟩)))
                                    (.reject ⟨506, of_decide_eq_true rfl⟩))
                                  (.reject ⟨523, of_decide_eq_true rfl⟩)))
                              (.reject ⟨642, of_decide_eq_true rfl⟩))
                            (.reject ⟨439, of_decide_eq_true rfl⟩))
                          (.reject ⟨153, of_decide_eq_true rfl⟩))
                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                      (.reject ⟨138, of_decide_eq_true rfl⟩))
                    (.reject ⟨28, of_decide_eq_true rfl⟩))
                  (.split ⟨97, of_decide_eq_true rfl⟩
                    (.split ⟨74, of_decide_eq_true rfl⟩
                      (.split ⟨87, of_decide_eq_true rfl⟩
                        (.split ⟨4, of_decide_eq_true rfl⟩
                          (.split ⟨84, of_decide_eq_true rfl⟩
                            (.split ⟨40, of_decide_eq_true rfl⟩
                              (.split ⟨41, of_decide_eq_true rfl⟩
                                (.split ⟨39, of_decide_eq_true rfl⟩
                                  (.split ⟨89, of_decide_eq_true rfl⟩
                                    (.split ⟨94, of_decide_eq_true rfl⟩
                                      (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨547, of_decide_eq_true rfl⟩)
                                        (.accept ⟨559, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨597, of_decide_eq_true rfl⟩)
                                        (.accept ⟨605, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                      (.reject ⟨506, of_decide_eq_true rfl⟩))
                                    (.reject ⟨459, of_decide_eq_true rfl⟩))
                                  (.reject ⟨192, of_decide_eq_true rfl⟩))
                                (.reject ⟨199, of_decide_eq_true rfl⟩))
                              (.split ⟨7, of_decide_eq_true rfl⟩
                                (.split ⟨86, of_decide_eq_true rfl⟩
                                  (.accept ⟨548, of_decide_eq_true rfl⟩)
                                  (.accept ⟨560, of_decide_eq_true rfl⟩))
                                (.split ⟨17, of_decide_eq_true rfl⟩
                                  (.split ⟨38, of_decide_eq_true rfl⟩
                                    (.split ⟨86, of_decide_eq_true rfl⟩
                                      (.accept ⟨598, of_decide_eq_true rfl⟩)
                                      (.accept ⟨606, of_decide_eq_true rfl⟩))
                                    (.reject ⟨164, of_decide_eq_true rfl⟩))
                                  (.reject ⟨29, of_decide_eq_true rfl⟩))))
                            (.reject ⟨439, of_decide_eq_true rfl⟩))
                          (.reject ⟨12, of_decide_eq_true rfl⟩))
                        (.split ⟨86, of_decide_eq_true rfl⟩
                          (.reject ⟨455, of_decide_eq_true rfl⟩)
                          (.split ⟨40, of_decide_eq_true rfl⟩
                            (.split ⟨41, of_decide_eq_true rfl⟩
                              (.split ⟨39, of_decide_eq_true rfl⟩
                                (.split ⟨89, of_decide_eq_true rfl⟩
                                  (.split ⟨94, of_decide_eq_true rfl⟩
                                    (.split ⟨115, of_decide_eq_true rfl⟩
                                      (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨571, of_decide_eq_true rfl⟩)
                                        (.accept ⟨589, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨613, of_decide_eq_true rfl⟩)
                                        (.accept ⟨621, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                      (.reject ⟨616, of_decide_eq_true rfl⟩))
                                    (.reject ⟨506, of_decide_eq_true rfl⟩))
                                  (.reject ⟨459, of_decide_eq_true rfl⟩))
                                (.reject ⟨192, of_decide_eq_true rfl⟩))
                              (.reject ⟨199, of_decide_eq_true rfl⟩))
                            (.split ⟨7, of_decide_eq_true rfl⟩
                              (.split ⟨84, of_decide_eq_true rfl⟩
                                (.accept ⟨572, of_decide_eq_true rfl⟩)
                                (.accept ⟨590, of_decide_eq_true rfl⟩))
                              (.split ⟨17, of_decide_eq_true rfl⟩
                                (.split ⟨38, of_decide_eq_true rfl⟩
                                  (.split ⟨84, of_decide_eq_true rfl⟩
                                    (.accept ⟨614, of_decide_eq_true rfl⟩)
                                    (.accept ⟨622, of_decide_eq_true rfl⟩))
                                  (.reject ⟨164, of_decide_eq_true rfl⟩))
                                (.reject ⟨29, of_decide_eq_true rfl⟩))))))
                      (.reject ⟨366, of_decide_eq_true rfl⟩))
                    (.split ⟨39, of_decide_eq_true rfl⟩
                      (.split ⟨94, of_decide_eq_true rfl⟩
                        (.split ⟨41, of_decide_eq_true rfl⟩
                          (.reject ⟨524, of_decide_eq_true rfl⟩)
                          (.split ⟨78, of_decide_eq_true rfl⟩
                            (.split ⟨40, of_decide_eq_true rfl⟩
                              (.reject ⟨199, of_decide_eq_true rfl⟩)
                              (.split ⟨50, of_decide_eq_true rfl⟩
                                (.split ⟨89, of_decide_eq_true rfl⟩
                                  (.reject ⟨525, of_decide_eq_true rfl⟩)
                                  (.split ⟨115, of_decide_eq_true rfl⟩
                                    (.split ⟨87, of_decide_eq_true rfl⟩
                                      (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨549, of_decide_eq_true rfl⟩)
                                        (.accept ⟨561, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨599, of_decide_eq_true rfl⟩)
                                        (.accept ⟨607, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                      (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨573, of_decide_eq_true rfl⟩)
                                        (.accept ⟨591, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨615, of_decide_eq_true rfl⟩)
                                        (.accept ⟨623, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))))
                                    (.reject ⟨616, of_decide_eq_true rfl⟩)))
                                (.reject ⟨300, of_decide_eq_true rfl⟩)))
                            (.reject ⟨198, of_decide_eq_true rfl⟩)))
                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                      (.reject ⟨523, of_decide_eq_true rfl⟩))))
                (.reject ⟨741, of_decide_eq_true rfl⟩))
              (.reject ⟨357, of_decide_eq_true rfl⟩))
            (.reject ⟨348, of_decide_eq_true rfl⟩))
          (.reject ⟨115, of_decide_eq_true rfl⟩))
        (.split ⟨81, of_decide_eq_true rfl⟩
          (.reject ⟨494, of_decide_eq_true rfl⟩)
          (.split ⟨35, of_decide_eq_true rfl⟩
            (.reject ⟨420, of_decide_eq_true rfl⟩)
            (.split ⟨18, of_decide_eq_true rfl⟩
              (.split ⟨138, of_decide_eq_true rfl⟩
                (.reject ⟨496, of_decide_eq_true rfl⟩)
                (.split ⟨67, of_decide_eq_true rfl⟩
                  (.split ⟨98, of_decide_eq_true rfl⟩
                    (.reject ⟨742, of_decide_eq_true rfl⟩)
                    (.split ⟨89, of_decide_eq_true rfl⟩
                      (.split ⟨97, of_decide_eq_true rfl⟩
                        (.split ⟨74, of_decide_eq_true rfl⟩
                          (.split ⟨87, of_decide_eq_true rfl⟩
                            (.split ⟨4, of_decide_eq_true rfl⟩
                              (.split ⟨72, of_decide_eq_true rfl⟩
                                (.split ⟨84, of_decide_eq_true rfl⟩
                                  (.split ⟨40, of_decide_eq_true rfl⟩
                                    (.split ⟨41, of_decide_eq_true rfl⟩
                                      (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨670, of_decide_eq_true rfl⟩)
                                        (.accept ⟨682, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨702, of_decide_eq_true rfl⟩)
                                        (.accept ⟨709, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨765, of_decide_eq_true rfl⟩)
                                        (.accept ⟨777, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨796, of_decide_eq_true rfl⟩)
                                        (.accept ⟨803, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨381, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨347, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                      (.reject ⟨199, of_decide_eq_true rfl⟩))
                                    (.split ⟨82, of_decide_eq_true rfl⟩
                                      (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨490, of_decide_eq_true rfl⟩)
                                        (.split ⟨111, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.reject ⟨737, of_decide_eq_true rfl⟩)
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨119, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨671, of_decide_eq_true rfl⟩)
                                        (.accept ⟨683, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨703, of_decide_eq_true rfl⟩)
                                        (.accept ⟨710, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨766, of_decide_eq_true rfl⟩)
                                        (.accept ⟨778, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨797, of_decide_eq_true rfl⟩)
                                        (.accept ⟨804, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨381, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨197, of_decide_eq_true rfl⟩))
                                        (.reject ⟨191, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨622, of_decide_eq_true rfl⟩))
                                        (.reject ⟨594, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨362, of_decide_eq_true rfl⟩))
                                        (.reject ⟨177, of_decide_eq_true rfl⟩))
                                      (.reject ⟨422, of_decide_eq_true rfl⟩)))
                                  (.reject ⟨439, of_decide_eq_true rfl⟩))
                                (.reject ⟨359, of_decide_eq_true rfl⟩))
                              (.reject ⟨12, of_decide_eq_true rfl⟩))
                            (.split ⟨86, of_decide_eq_true rfl⟩
                              (.reject ⟨455, of_decide_eq_true rfl⟩)
                              (.split ⟨40, of_decide_eq_true rfl⟩
                                (.split ⟨41, of_decide_eq_true rfl⟩
                                  (.split ⟨39, of_decide_eq_true rfl⟩
                                    (.split ⟨64, of_decide_eq_true rfl⟩
                                      (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨692, of_decide_eq_true rfl⟩)
                                        (.accept ⟨784, of_decide_eq_true rfl⟩))
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨72, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨716, of_decide_eq_true rfl⟩)
                                        (.accept ⟨723, of_decide_eq_true rfl⟩))
                                        (.reject ⟨357, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨810, of_decide_eq_true rfl⟩)
                                        (.accept ⟨817, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                      (.reject ⟨347, of_decide_eq_true rfl⟩))
                                    (.reject ⟨192, of_decide_eq_true rfl⟩))
                                  (.reject ⟨199, of_decide_eq_true rfl⟩))
                                (.split ⟨82, of_decide_eq_true rfl⟩
                                  (.split ⟨38, of_decide_eq_true rfl⟩
                                    (.split ⟨73, of_decide_eq_true rfl⟩
                                      (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨490, of_decide_eq_true rfl⟩)
                                        (.split ⟨111, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.reject ⟨737, of_decide_eq_true rfl⟩)
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨119, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨693, of_decide_eq_true rfl⟩)
                                        (.accept ⟨785, of_decide_eq_true rfl⟩))
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨72, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨717, of_decide_eq_true rfl⟩)
                                        (.accept ⟨724, of_decide_eq_true rfl⟩))
                                        (.reject ⟨357, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨811, of_decide_eq_true rfl⟩)
                                        (.accept ⟨818, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨197, of_decide_eq_true rfl⟩))
                                        (.reject ⟨191, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨622, of_decide_eq_true rfl⟩))
                                        (.reject ⟨594, of_decide_eq_true rfl⟩)))
                                      (.reject ⟨362, of_decide_eq_true rfl⟩))
                                    (.reject ⟨177, of_decide_eq_true rfl⟩))
                                  (.reject ⟨422, of_decide_eq_true rfl⟩)))))
                          (.reject ⟨366, of_decide_eq_true rfl⟩))
                        (.reject ⟨525, of_decide_eq_true rfl⟩))
                      (.reject ⟨745, of_decide_eq_true rfl⟩)))
                  (.reject ⟨739, of_decide_eq_true rfl⟩)))
              (.reject ⟨64, of_decide_eq_true rfl⟩)))))))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch53Checked : Certificate.checkMask projection candidates clauses
    535218235680925842614647685148624590288715776
    92842093432305793188052103452343017052051496
    certificateBranch53 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch51 : Certificate 149 1467 991 :=
  .split ⟨123, of_decide_eq_true rfl⟩ certificateBranch52
    certificateBranch53

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch51Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168108045959168
    92842093432305793188052103452343017052051496
    certificateBranch51 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047101876335320701918168108045959168
    92842093432305793188052103452343017052051496
    535218235680925842614647685148624590288715776
    92842104066129759467379086682799499294808104
    ⟨123, of_decide_eq_true rfl⟩ certificateBranch52 certificateBranch53
    (by decide +kernel) certificateBranch52Checked certificateBranch53Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch54 : Certificate 149 1467 991 :=
  (.reject ⟨501, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch54Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168108045961216
    92842093432305793188052103452343017052049448
    certificateBranch54 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch50 : Certificate 149 1467 991 :=
  .split ⟨11, of_decide_eq_true rfl⟩ certificateBranch51
    certificateBranch54

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch50Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168108045959168
    92842093432305793188052103452343017052049448
    certificateBranch50 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047101876335320701918168108045959168
    92842093432305793188052103452343017052049448
    535218225047101876335320701918168108045961216
    92842093432305793188052103452343017052051496
    ⟨11, of_decide_eq_true rfl⟩ certificateBranch51 certificateBranch54
    (by decide +kernel) certificateBranch51Checked certificateBranch54Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch55 : Certificate 149 1467 991 :=
  (.split ⟨11, of_decide_eq_true rfl⟩
    (.reject ⟨266, of_decide_eq_true rfl⟩)
    (.split ⟨7, of_decide_eq_true rfl⟩
      (.split ⟨84, of_decide_eq_true rfl⟩
        (.split ⟨68, of_decide_eq_true rfl⟩
          (.reject ⟨267, of_decide_eq_true rfl⟩)
          (.split ⟨72, of_decide_eq_true rfl⟩
            (.split ⟨138, of_decide_eq_true rfl⟩
              (.split ⟨123, of_decide_eq_true rfl⟩
                (.split ⟨86, of_decide_eq_true rfl⟩
                  (.split ⟨98, of_decide_eq_true rfl⟩
                    (.split ⟨38, of_decide_eq_true rfl⟩
                      (.split ⟨17, of_decide_eq_true rfl⟩
                        (.split ⟨87, of_decide_eq_true rfl⟩
                          (.split ⟨4, of_decide_eq_true rfl⟩
                            (.split ⟨29, of_decide_eq_true rfl⟩
                              (.split ⟨78, of_decide_eq_true rfl⟩
                                (.split ⟨50, of_decide_eq_true rfl⟩
                                  (.split ⟨96, of_decide_eq_true rfl⟩
                                    (.split ⟨120, of_decide_eq_true rfl⟩
                                      (.split ⟨97, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨520, of_decide_eq_true rfl⟩)
                                        (.accept ⟨521, of_decide_eq_true rfl⟩))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨659, of_decide_eq_true rfl⟩)
                                        (.accept ⟨754, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨347, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨490, of_decide_eq_true rfl⟩)
                                        (.split ⟨82, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨111, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨660, of_decide_eq_true rfl⟩)
                                        (.accept ⟨755, of_decide_eq_true rfl⟩))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨622, of_decide_eq_true rfl⟩))
                                        (.reject ⟨594, of_decide_eq_true rfl⟩))
                                        (.reject ⟨362, of_decide_eq_true rfl⟩))
                                        (.reject ⟨423, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨366, of_decide_eq_true rfl⟩))
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨524, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.reject ⟨525, of_decide_eq_true rfl⟩)
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨522, of_decide_eq_true rfl⟩)
                                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨661, of_decide_eq_true rfl⟩)
                                        (.accept ⟨756, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨523, of_decide_eq_true rfl⟩)))
                                      (.reject ⟨642, of_decide_eq_true rfl⟩))
                                    (.reject ⟨511, of_decide_eq_true rfl⟩))
                                  (.reject ⟨300, of_decide_eq_true rfl⟩))
                                (.reject ⟨384, of_decide_eq_true rfl⟩))
                              (.reject ⟨153, of_decide_eq_true rfl⟩))
                            (.reject ⟨12, of_decide_eq_true rfl⟩))
                          (.reject ⟨138, of_decide_eq_true rfl⟩))
                        (.reject ⟨131, of_decide_eq_true rfl⟩))
                      (.reject ⟨123, of_decide_eq_true rfl⟩))
                    (.reject ⟨44, of_decide_eq_true rfl⟩))
                  (.reject ⟨39, of_decide_eq_true rfl⟩))
                (.split ⟨92, of_decide_eq_true rfl⟩
                  (.split ⟨25, of_decide_eq_true rfl⟩
                    (.split ⟨64, of_decide_eq_true rfl⟩
                      (.split ⟨51, of_decide_eq_true rfl⟩
                        (.reject ⟨660, of_decide_eq_true rfl⟩)
                        (.split ⟨100, of_decide_eq_true rfl⟩
                          (.reject ⟨661, of_decide_eq_true rfl⟩)
                          (.split ⟨98, of_decide_eq_true rfl⟩
                            (.split ⟨87, of_decide_eq_true rfl⟩
                              (.split ⟨4, of_decide_eq_true rfl⟩
                                (.split ⟨29, of_decide_eq_true rfl⟩
                                  (.split ⟨86, of_decide_eq_true rfl⟩
                                    (.split ⟨78, of_decide_eq_true rfl⟩
                                      (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨120, of_decide_eq_true rfl⟩
                                        (.split ⟨97, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨524, of_decide_eq_true rfl⟩)
                                        (.accept ⟨525, of_decide_eq_true rfl⟩))
                                        (.reject ⟨366, of_decide_eq_true rfl⟩))
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨524, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.accept ⟨526, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨523, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨642, of_decide_eq_true rfl⟩))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                      (.reject ⟨510, of_decide_eq_true rfl⟩))
                                    (.reject ⟨268, of_decide_eq_true rfl⟩))
                                  (.reject ⟨153, of_decide_eq_true rfl⟩))
                                (.reject ⟨12, of_decide_eq_true rfl⟩))
                              (.reject ⟨138, of_decide_eq_true rfl⟩))
                            (.split ⟨78, of_decide_eq_true rfl⟩
                              (.reject ⟨534, of_decide_eq_true rfl⟩)
                              (.split ⟨32, of_decide_eq_true rfl⟩
                                (.reject ⟨382, of_decide_eq_true rfl⟩)
                                (.split ⟨50, of_decide_eq_true rfl⟩
                                  (.reject ⟨383, of_decide_eq_true rfl⟩)
                                  (.split ⟨112, of_decide_eq_true rfl⟩
                                    (.split ⟨88, of_decide_eq_true rfl⟩
                                      (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨510, of_decide_eq_true rfl⟩)
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.reject ⟨268, of_decide_eq_true rfl⟩)
                                        (.split ⟨97, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨579, of_decide_eq_true rfl⟩)
                                        (.accept ⟨580, of_decide_eq_true rfl⟩))
                                        (.reject ⟨366, of_decide_eq_true rfl⟩))
                                        (.split ⟨82, of_decide_eq_true rfl⟩
                                        (.reject ⟨522, of_decide_eq_true rfl⟩)
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨524, of_decide_eq_true rfl⟩)
                                        (.reject ⟨198, of_decide_eq_true rfl⟩))
                                        (.reject ⟨421, of_decide_eq_true rfl⟩))))))
                                      (.reject ⟨388, of_decide_eq_true rfl⟩))
                                    (.reject ⟨302, of_decide_eq_true rfl⟩))))))))
                      (.reject ⟨348, of_decide_eq_true rfl⟩))
                    (.reject ⟨115, of_decide_eq_true rfl⟩))
                  (.reject ⟨496, of_decide_eq_true rfl⟩)))
              (.reject ⟨738, of_decide_eq_true rfl⟩))
            (.reject ⟨355, of_decide_eq_true rfl⟩)))
        (.reject ⟨38, of_decide_eq_true rfl⟩))
      (.reject ⟨36, of_decide_eq_true rfl⟩)))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch55Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335321292213978466751610880
    92842093432305793188051513156532658346397736
    certificateBranch55 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
