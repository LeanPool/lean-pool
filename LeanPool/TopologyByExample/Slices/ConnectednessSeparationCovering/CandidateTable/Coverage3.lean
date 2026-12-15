/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateTable.Coverage2

/-! # Coverage certificate for the topology profiles -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch49 : Certificate 149 1467 991 :=
  .split ⟨69, of_decide_eq_true rfl⟩ certificateBranch50
    certificateBranch55

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch49Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168108045959168
    92842093432305793188051513156532658346397736
    certificateBranch49 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047101876335320701918168108045959168
    92842093432305793188051513156532658346397736
    535218225047101876335321292213978466751610880
    92842093432305793188052103452343017052049448
    ⟨69, of_decide_eq_true rfl⟩ certificateBranch50 certificateBranch55
    (by decide +kernel) certificateBranch50Checked certificateBranch55Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch56 : Certificate 149 1467 991 :=
  (.reject ⟨128, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch56Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918449583022669824
    92842093432305793188051513156251183369687080
    certificateBranch56 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert74 : Certificate 149 1467 991 :=
  .split ⟨48, of_decide_eq_true rfl⟩ certificateBranch49
    certificateBranch56

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert74Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168108045959168
    92842093432305793188051513156251183369687080
    cert74 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047101876335320701918168108045959168
    92842093432305793188051513156251183369687080
    535218225047101876335320701918449583022669824
    92842093432305793188051513156532658346397736
    ⟨48, of_decide_eq_true rfl⟩ certificateBranch49 certificateBranch56
    (by decide +kernel) certificateBranch49Checked certificateBranch56Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert72 : Certificate 149 1467 991 :=
  .split ⟨27, of_decide_eq_true rfl⟩ cert73
    cert74

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert72Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168107911741440
    92842093432305793188051513156251183369687080
    cert72 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047101876335320701918168107911741440
    92842093432305793188051513156251183369687080
    535218225047101876335320701918168108045959168
    92842093432305793188051513156251183503904808
    ⟨27, of_decide_eq_true rfl⟩ cert73 cert74
    (by decide +kernel) cert73Checked cert74Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert75 : Certificate 149 1467 991 :=
  (.reject ⟨307, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert75Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701922671707539111936
    92842093432305793188051513151747583742316584
    cert75 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert71 : Certificate 149 1467 991 :=
  .split ⟨52, of_decide_eq_true rfl⟩ cert72
    cert75

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert71Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168107911741440
    92842093432305793188051513151747583742316584
    cert71 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047101876335320701918168107911741440
    92842093432305793188051513151747583742316584
    535218225047101876335320701922671707539111936
    92842093432305793188051513156251183369687080
    ⟨52, of_decide_eq_true rfl⟩ cert72 cert75
    (by decide +kernel) cert72Checked cert75Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert76 : Certificate 149 1467 991 :=
  (.reject ⟨21, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert76Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168107911741472
    92842093432305793188051513151747583742316552
    cert76 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert70 : Certificate 149 1467 991 :=
  .split ⟨5, of_decide_eq_true rfl⟩ cert71
    cert76

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert70Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168107911741440
    92842093432305793188051513151747583742316552
    cert70 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047101876335320701918168107911741440
    92842093432305793188051513151747583742316552
    535218225047101876335320701918168107911741472
    92842093432305793188051513151747583742316584
    ⟨5, of_decide_eq_true rfl⟩ cert71 cert76
    (by decide +kernel) cert71Checked cert76Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch60 : Certificate 149 1467 991 :=
  (.reject ⟨575, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch60Checked : Certificate.checkMask projection candidates clauses
    535218225047426394888979128644951263932317696
    92842093431981274653887015266250323163878536
    certificateBranch60 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch62 : Certificate 149 1467 991 :=
  (.reject ⟨34, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch62Checked : Certificate.checkMask projection candidates clauses
    535218225047426394888979128644951263932318720
    92842093433279348868520722173382947246182536
    certificateBranch62 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch64 : Certificate 149 1467 991 :=
  (.reject ⟨584, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch64Checked : Certificate.checkMask projection candidates clauses
    535218225048724469103612835552083888014623744
    92842093431981274653888195857871040575180936
    certificateBranch64 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch68 : Certificate 149 1467 991 :=
  (.split ⟨2, of_decide_eq_true rfl⟩
    (.split ⟨11, of_decide_eq_true rfl⟩
      (.split ⟨29, of_decide_eq_true rfl⟩
        (.split ⟨69, of_decide_eq_true rfl⟩
          (.split ⟨61, of_decide_eq_true rfl⟩
            (.split ⟨98, of_decide_eq_true rfl⟩
              (.split ⟨78, of_decide_eq_true rfl⟩
                (.split ⟨72, of_decide_eq_true rfl⟩
                  (.split ⟨104, of_decide_eq_true rfl⟩
                    (.split ⟨120, of_decide_eq_true rfl⟩
                      (.split ⟨123, of_decide_eq_true rfl⟩
                        (.split ⟨138, of_decide_eq_true rfl⟩
                          (.split ⟨97, of_decide_eq_true rfl⟩
                            (.split ⟨74, of_decide_eq_true rfl⟩
                              (.split ⟨25, of_decide_eq_true rfl⟩
                                (.split ⟨5, of_decide_eq_true rfl⟩
                                  (.split ⟨40, of_decide_eq_true rfl⟩
                                    (.split ⟨41, of_decide_eq_true rfl⟩
                                      (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨481, of_decide_eq_true rfl⟩)
                                        (.accept ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨629, of_decide_eq_true rfl⟩)
                                        (.accept ⟨637, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.accept ⟨497, of_decide_eq_true rfl⟩)
                                        (.accept ⟨645, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨347, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                      (.reject ⟨199, of_decide_eq_true rfl⟩))
                                    (.split ⟨92, of_decide_eq_true rfl⟩
                                      (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨482, of_decide_eq_true rfl⟩)
                                        (.accept ⟨490, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.accept ⟨498, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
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
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨630, of_decide_eq_true rfl⟩)
                                        (.accept ⟨638, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.accept ⟨646, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨622, of_decide_eq_true rfl⟩))
                                        (.reject ⟨294, of_decide_eq_true rfl⟩))
                                        (.reject ⟨586, of_decide_eq_true rfl⟩))
                                        (.reject ⟨362, of_decide_eq_true rfl⟩))
                                        (.reject ⟨177, of_decide_eq_true rfl⟩))
                                        (.reject ⟨423, of_decide_eq_true rfl⟩)))))
                                  (.reject ⟨17, of_decide_eq_true rfl⟩))
                                (.split ⟨92, of_decide_eq_true rfl⟩
                                  (.reject ⟨115, of_decide_eq_true rfl⟩)
                                  (.split ⟨28, of_decide_eq_true rfl⟩
                                    (.split ⟨40, of_decide_eq_true rfl⟩
                                      (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨730, of_decide_eq_true rfl⟩)
                                        (.reject ⟨116, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.accept ⟨742, of_decide_eq_true rfl⟩)))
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
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨731, of_decide_eq_true rfl⟩)
                                        (.reject ⟨116, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.accept ⟨743, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨622, of_decide_eq_true rfl⟩))
                                        (.reject ⟨294, of_decide_eq_true rfl⟩))
                                        (.reject ⟨586, of_decide_eq_true rfl⟩))
                                        (.reject ⟨362, of_decide_eq_true rfl⟩))
                                        (.reject ⟨177, of_decide_eq_true rfl⟩))
                                        (.reject ⟨423, of_decide_eq_true rfl⟩))))
                                    (.reject ⟨148, of_decide_eq_true rfl⟩))))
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
                                        (.split ⟨5, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨483, of_decide_eq_true rfl⟩)
                                        (.accept ⟨491, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.accept ⟨499, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.reject ⟨17, of_decide_eq_true rfl⟩))
                                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨5, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨631, of_decide_eq_true rfl⟩)
                                        (.accept ⟨639, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.accept ⟨647, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨17, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨732, of_decide_eq_true rfl⟩)
                                        (.reject ⟨116, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.accept ⟨744, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩)))))
                                (.reject ⟨506, of_decide_eq_true rfl⟩))
                              (.reject ⟨523, of_decide_eq_true rfl⟩)))
                          (.reject ⟨742, of_decide_eq_true rfl⟩))
                        (.reject ⟨659, of_decide_eq_true rfl⟩))
                      (.reject ⟨639, of_decide_eq_true rfl⟩))
                    (.reject ⟨546, of_decide_eq_true rfl⟩))
                  (.reject ⟨358, of_decide_eq_true rfl⟩))
                (.reject ⟨386, of_decide_eq_true rfl⟩))
              (.reject ⟨532, of_decide_eq_true rfl⟩))
            (.reject ⟨341, of_decide_eq_true rfl⟩))
          (.reject ⟨266, of_decide_eq_true rfl⟩))
        (.reject ⟨151, of_decide_eq_true rfl⟩))
      (.reject ⟨37, of_decide_eq_true rfl⟩))
    (.reject ⟨0, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch68Checked : Certificate.checkMask projection candidates clauses
    535218225048724469103614016143704605425927168
    94235890006889448503753311941333045085212808
    certificateBranch68 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch69 : Certificate 149 1467 991 :=
  (.split ⟨48, of_decide_eq_true rfl⟩
    (.split ⟨95, of_decide_eq_true rfl⟩
      (.split ⟨124, of_decide_eq_true rfl⟩
        (.split ⟨123, of_decide_eq_true rfl⟩
          (.split ⟨11, of_decide_eq_true rfl⟩
            (.split ⟨25, of_decide_eq_true rfl⟩
              (.split ⟨5, of_decide_eq_true rfl⟩
                (.split ⟨38, of_decide_eq_true rfl⟩
                  (.split ⟨17, of_decide_eq_true rfl⟩
                    (.split ⟨86, of_decide_eq_true rfl⟩
                      (.split ⟨69, of_decide_eq_true rfl⟩
                        (.split ⟨72, of_decide_eq_true rfl⟩
                          (.split ⟨73, of_decide_eq_true rfl⟩
                            (.split ⟨78, of_decide_eq_true rfl⟩
                              (.split ⟨50, of_decide_eq_true rfl⟩
                                (.split ⟨87, of_decide_eq_true rfl⟩
                                  (.split ⟨4, of_decide_eq_true rfl⟩
                                    (.split ⟨96, of_decide_eq_true rfl⟩
                                      (.split ⟨98, of_decide_eq_true rfl⟩
                                        (.split ⟨29, of_decide_eq_true rfl⟩
                                        (.split ⟨111, of_decide_eq_true rfl⟩
                                        (.split ⟨120, of_decide_eq_true rfl⟩
                                        (.split ⟨138, of_decide_eq_true rfl⟩
                                        (.split ⟨97, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.accept ⟨509, of_decide_eq_true rfl⟩)
                                        (.accept ⟨657, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨347, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.accept ⟨510, of_decide_eq_true rfl⟩)
                                        (.accept ⟨658, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨366, of_decide_eq_true rfl⟩))
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨524, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.accept ⟨511, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨523, of_decide_eq_true rfl⟩))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.reject ⟨492, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨742, of_decide_eq_true rfl⟩))
                                        (.reject ⟨642, of_decide_eq_true rfl⟩))
                                        (.reject ⟨586, of_decide_eq_true rfl⟩))
                                        (.reject ⟨153, of_decide_eq_true rfl⟩))
                                        (.reject ⟨533, of_decide_eq_true rfl⟩))
                                      (.reject ⟨511, of_decide_eq_true rfl⟩))
                                    (.reject ⟨12, of_decide_eq_true rfl⟩))
                                  (.reject ⟨455, of_decide_eq_true rfl⟩))
                                (.reject ⟨300, of_decide_eq_true rfl⟩))
                              (.reject ⟨384, of_decide_eq_true rfl⟩))
                            (.reject ⟨364, of_decide_eq_true rfl⟩))
                          (.reject ⟨357, of_decide_eq_true rfl⟩))
                        (.reject ⟨266, of_decide_eq_true rfl⟩))
                      (.reject ⟨137, of_decide_eq_true rfl⟩))
                    (.reject ⟨131, of_decide_eq_true rfl⟩))
                  (.reject ⟨123, of_decide_eq_true rfl⟩))
                (.reject ⟨17, of_decide_eq_true rfl⟩))
              (.reject ⟨114, of_decide_eq_true rfl⟩))
            (.reject ⟨45, of_decide_eq_true rfl⟩))
          (.split ⟨51, of_decide_eq_true rfl⟩
            (.reject ⟨660, of_decide_eq_true rfl⟩)
            (.split ⟨100, of_decide_eq_true rfl⟩
              (.reject ⟨661, of_decide_eq_true rfl⟩)
              (.split ⟨69, of_decide_eq_true rfl⟩
                (.split ⟨11, of_decide_eq_true rfl⟩
                  (.split ⟨92, of_decide_eq_true rfl⟩
                    (.split ⟨25, of_decide_eq_true rfl⟩
                      (.split ⟨5, of_decide_eq_true rfl⟩
                        (.split ⟨64, of_decide_eq_true rfl⟩
                          (.split ⟨72, of_decide_eq_true rfl⟩
                            (.split ⟨138, of_decide_eq_true rfl⟩
                              (.split ⟨97, of_decide_eq_true rfl⟩
                                (.split ⟨74, of_decide_eq_true rfl⟩
                                  (.split ⟨98, of_decide_eq_true rfl⟩
                                    (.split ⟨87, of_decide_eq_true rfl⟩
                                      (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨29, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨120, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨516, of_decide_eq_true rfl⟩)
                                        (.accept ⟨539, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨517, of_decide_eq_true rfl⟩)
                                        (.accept ⟨540, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨642, of_decide_eq_true rfl⟩))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨385, of_decide_eq_true rfl⟩))
                                        (.reject ⟨153, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                      (.reject ⟨138, of_decide_eq_true rfl⟩))
                                    (.split ⟨87, of_decide_eq_true rfl⟩
                                      (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨551, of_decide_eq_true rfl⟩)
                                        (.accept ⟨563, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨552, of_decide_eq_true rfl⟩)
                                        (.accept ⟨564, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨385, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                      (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨575, of_decide_eq_true rfl⟩)
                                        (.accept ⟨576, of_decide_eq_true rfl⟩)))))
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
                                        (.split ⟨98, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨29, of_decide_eq_true rfl⟩
                                        (.split ⟨120, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨518, of_decide_eq_true rfl⟩)
                                        (.accept ⟨541, of_decide_eq_true rfl⟩))
                                        (.reject ⟨642, of_decide_eq_true rfl⟩))
                                        (.reject ⟨153, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.reject ⟨138, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨553, of_decide_eq_true rfl⟩)
                                        (.accept ⟨565, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.accept ⟨577, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨198, of_decide_eq_true rfl⟩)))
                                    (.reject ⟨506, of_decide_eq_true rfl⟩))
                                  (.reject ⟨523, of_decide_eq_true rfl⟩)))
                              (.reject ⟨741, of_decide_eq_true rfl⟩))
                            (.reject ⟨357, of_decide_eq_true rfl⟩))
                          (.reject ⟨348, of_decide_eq_true rfl⟩))
                        (.reject ⟨17, of_decide_eq_true rfl⟩))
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
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨5, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨673, of_decide_eq_true rfl⟩)
                                        (.accept ⟨685, of_decide_eq_true rfl⟩))
                                        (.reject ⟨17, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨768, of_decide_eq_true rfl⟩)
                                        (.reject ⟨116, of_decide_eq_true rfl⟩)))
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
                                        (.split ⟨5, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨674, of_decide_eq_true rfl⟩)
                                        (.accept ⟨686, of_decide_eq_true rfl⟩))
                                        (.reject ⟨17, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨769, of_decide_eq_true rfl⟩)
                                        (.reject ⟨116, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨197, of_decide_eq_true rfl⟩))
                                        (.reject ⟨191, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨622, of_decide_eq_true rfl⟩))
                                        (.reject ⟨586, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨362, of_decide_eq_true rfl⟩))
                                        (.reject ⟨177, of_decide_eq_true rfl⟩))
                                        (.reject ⟨422, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨385, of_decide_eq_true rfl⟩))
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
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨695, of_decide_eq_true rfl⟩)
                                        (.accept ⟨787, of_decide_eq_true rfl⟩))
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
                                        (.accept ⟨696, of_decide_eq_true rfl⟩)
                                        (.accept ⟨788, of_decide_eq_true rfl⟩))
                                        (.reject ⟨197, of_decide_eq_true rfl⟩))
                                        (.reject ⟨191, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨622, of_decide_eq_true rfl⟩))
                                        (.reject ⟨586, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨362, of_decide_eq_true rfl⟩))
                                        (.reject ⟨177, of_decide_eq_true rfl⟩))
                                        (.reject ⟨422, of_decide_eq_true rfl⟩)))))
                                      (.reject ⟨366, of_decide_eq_true rfl⟩))
                                    (.reject ⟨525, of_decide_eq_true rfl⟩))
                                  (.reject ⟨745, of_decide_eq_true rfl⟩)))
                              (.reject ⟨739, of_decide_eq_true rfl⟩)))
                          (.reject ⟨64, of_decide_eq_true rfl⟩)))))
                  (.reject ⟨40, of_decide_eq_true rfl⟩))
                (.split ⟨11, of_decide_eq_true rfl⟩
                  (.reject ⟨266, of_decide_eq_true rfl⟩)
                  (.split ⟨68, of_decide_eq_true rfl⟩
                    (.reject ⟨267, of_decide_eq_true rfl⟩)
                    (.split ⟨72, of_decide_eq_true rfl⟩
                      (.split ⟨97, of_decide_eq_true rfl⟩
                        (.split ⟨74, of_decide_eq_true rfl⟩
                          (.split ⟨138, of_decide_eq_true rfl⟩
                            (.split ⟨92, of_decide_eq_true rfl⟩
                              (.split ⟨25, of_decide_eq_true rfl⟩
                                (.split ⟨5, of_decide_eq_true rfl⟩
                                  (.split ⟨64, of_decide_eq_true rfl⟩
                                    (.split ⟨98, of_decide_eq_true rfl⟩
                                      (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨29, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨120, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨528, of_decide_eq_true rfl⟩)
                                        (.accept ⟨529, of_decide_eq_true rfl⟩))
                                        (.reject ⟨642, of_decide_eq_true rfl⟩))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨385, of_decide_eq_true rfl⟩))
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
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.reject ⟨385, of_decide_eq_true rfl⟩)
                                        (.split ⟨113, of_decide_eq_true rfl⟩
                                        (.reject ⟨387, of_decide_eq_true rfl⟩)
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨582, of_decide_eq_true rfl⟩)
                                        (.accept ⟨583, of_decide_eq_true rfl⟩))
                                        (.reject ⟨609, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨388, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨302, of_decide_eq_true rfl⟩))))))
                                    (.reject ⟨348, of_decide_eq_true rfl⟩))
                                  (.reject ⟨17, of_decide_eq_true rfl⟩))
                                (.reject ⟨115, of_decide_eq_true rfl⟩))
                              (.reject ⟨496, of_decide_eq_true rfl⟩))
                            (.reject ⟨738, of_decide_eq_true rfl⟩))
                          (.reject ⟨366, of_decide_eq_true rfl⟩))
                        (.reject ⟨527, of_decide_eq_true rfl⟩))
                      (.reject ⟨355, of_decide_eq_true rfl⟩))))))))
        (.reject ⟨646, of_decide_eq_true rfl⟩))
      (.reject ⟨508, of_decide_eq_true rfl⟩))
    (.reject ⟨128, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch69Checked : Certificate.checkMask projection candidates clauses
    535218225048724469103614016143704605560144896
    94235890006889448503753311941333044950995080
    certificateBranch69 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch67 : Certificate 149 1467 991 :=
  .split ⟨27, of_decide_eq_true rfl⟩ certificateBranch68
    certificateBranch69

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch67Checked : Certificate.checkMask projection candidates clauses
    535218225048724469103614016143704605425927168
    94235890006889448503753311941333044950995080
    certificateBranch67 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225048724469103614016143704605425927168
    94235890006889448503753311941333044950995080
    535218225048724469103614016143704605560144896
    94235890006889448503753311941333045085212808
    ⟨27, of_decide_eq_true rfl⟩ certificateBranch68 certificateBranch69
    (by decide +kernel) certificateBranch68Checked certificateBranch69Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch70 : Certificate 149 1467 991 :=
  (.reject ⟨749, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch70Checked : Certificate.checkMask projection candidates clauses
    536612021623632633049959998535745128020050944
    92842093431981284557407329549292522356871304
    certificateBranch70 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch66 : Certificate 149 1467 991 :=
  .split ⟨140, of_decide_eq_true rfl⟩ certificateBranch67
    certificateBranch70

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch66Checked : Certificate.checkMask projection candidates clauses
    535218225048724469103614016143704605425927168
    92842093431981284557407329549292522356871304
    certificateBranch66 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225048724469103614016143704605425927168
    92842093431981284557407329549292522356871304
    536612021623632633049959998535745128020050944
    94235890006889448503753311941333044950995080
    ⟨140, of_decide_eq_true rfl⟩ certificateBranch67 certificateBranch70
    (by decide +kernel) certificateBranch67Checked certificateBranch70Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch71 : Certificate 149 1467 991 :=
  (.reject ⟨352, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch71Checked : Certificate.checkMask projection candidates clauses
    535218225048724479007134330426746804618920960
    92842093431981274653887015266250323163877512
    certificateBranch71 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch65 : Certificate 149 1467 991 :=
  .split ⟨93, of_decide_eq_true rfl⟩ certificateBranch66
    certificateBranch71

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch65Checked : Certificate.checkMask projection candidates clauses
    535218225048724469103614016143704605425927168
    92842093431981274653887015266250323163877512
    certificateBranch65 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225048724469103614016143704605425927168
    92842093431981274653887015266250323163877512
    535218225048724479007134330426746804618920960
    92842093431981284557407329549292522356871304
    ⟨93, of_decide_eq_true rfl⟩ certificateBranch66 certificateBranch71
    (by decide +kernel) certificateBranch66Checked certificateBranch71Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch63 : Certificate 149 1467 991 :=
  .split ⟨70, of_decide_eq_true rfl⟩ certificateBranch64
    certificateBranch65

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch63Checked : Certificate.checkMask projection candidates clauses
    535218225048724469103612835552083888014623744
    92842093431981274653887015266250323163877512
    certificateBranch63 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225048724469103612835552083888014623744
    92842093431981274653887015266250323163877512
    535218225048724469103614016143704605425927168
    92842093431981274653888195857871040575180936
    ⟨70, of_decide_eq_true rfl⟩ certificateBranch64 certificateBranch65
    (by decide +kernel) certificateBranch64Checked certificateBranch65Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch61 : Certificate 149 1467 991 :=
  .split ⟨110, of_decide_eq_true rfl⟩ certificateBranch62
    certificateBranch63

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch61Checked : Certificate.checkMask projection candidates clauses
    535218225047426394888979128644951263932318720
    92842093431981274653887015266250323163877512
    certificateBranch61 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047426394888979128644951263932318720
    92842093431981274653887015266250323163877512
    535218225048724469103612835552083888014623744
    92842093433279348868520722173382947246182536
    ⟨110, of_decide_eq_true rfl⟩ certificateBranch62 certificateBranch63
    (by decide +kernel) certificateBranch62Checked certificateBranch63Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch59 : Certificate 149 1467 991 :=
  .split ⟨10, of_decide_eq_true rfl⟩ certificateBranch60
    certificateBranch61

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch59Checked : Certificate.checkMask projection candidates clauses
    535218225047426394888979128644951263932317696
    92842093431981274653887015266250323163877512
    certificateBranch59 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047426394888979128644951263932317696
    92842093431981274653887015266250323163877512
    535218225047426394888979128644951263932318720
    92842093431981274653887015266250323163878536
    ⟨10, of_decide_eq_true rfl⟩ certificateBranch60 certificateBranch61
    (by decide +kernel) certificateBranch60Checked certificateBranch61Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch72 : Certificate 149 1467 991 :=
  (.reject ⟨441, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch72Checked : Certificate.checkMask projection candidates clauses
    535218225047426394908321941758785330727616512
    92842093431981274634544202152416256368578696
    certificateBranch72 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch58 : Certificate 149 1467 991 :=
  .split ⟨84, of_decide_eq_true rfl⟩ certificateBranch59
    certificateBranch72

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch58Checked : Certificate.checkMask projection candidates clauses
    535218225047426394888979128644951263932317696
    92842093431981274634544202152416256368578696
    certificateBranch58 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047426394888979128644951263932317696
    92842093431981274634544202152416256368578696
    535218225047426394908321941758785330727616512
    92842093431981274653887015266250323163877512
    ⟨84, of_decide_eq_true rfl⟩ certificateBranch59 certificateBranch72
    (by decide +kernel) certificateBranch59Checked certificateBranch72Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch73 : Certificate 149 1467 991 :=
  (.reject ⟨379, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch73Checked : Certificate.checkMask projection candidates clauses
    535218225047426394889130244372403092579155968
    92842093431981274634393086424964427721740424
    certificateBranch73 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch57 : Certificate 149 1467 991 :=
  .split ⟨77, of_decide_eq_true rfl⟩ certificateBranch58
    certificateBranch73

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch57Checked : Certificate.checkMask projection candidates clauses
    535218225047426394888979128644951263932317696
    92842093431981274634393086424964427721740424
    certificateBranch57 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047426394888979128644951263932317696
    92842093431981274634393086424964427721740424
    535218225047426394889130244372403092579155968
    92842093431981274634544202152416256368578696
    ⟨77, of_decide_eq_true rfl⟩ certificateBranch58 certificateBranch73
    (by decide +kernel) certificateBranch58Checked certificateBranch73Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch74 : Certificate 149 1467 991 :=
  (.reject ⟨30, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch74Checked : Certificate.checkMask projection candidates clauses
    535218225047426394888979128644951263932317824
    92842093431981274634393086424964427721740296
    certificateBranch74 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert77 : Certificate 149 1467 991 :=
  .split ⟨7, of_decide_eq_true rfl⟩ certificateBranch57
    certificateBranch74

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert77Checked : Certificate.checkMask projection candidates clauses
    535218225047426394888979128644951263932317696
    92842093431981274634393086424964427721740296
    cert77 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047426394888979128644951263932317696
    92842093431981274634393086424964427721740296
    535218225047426394888979128644951263932317824
    92842093431981274634393086424964427721740424
    ⟨7, of_decide_eq_true rfl⟩ certificateBranch57 certificateBranch74
    (by decide +kernel) certificateBranch57Checked certificateBranch74Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert69 : Certificate 149 1467 991 :=
  .split ⟨108, of_decide_eq_true rfl⟩ cert70
    cert77

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert69Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168107911741440
    92842093431981274634393086424964427721740296
    cert69 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047101876335320701918168107911741440
    92842093431981274634393086424964427721740296
    535218225047426394888979128644951263932317696
    92842093432305793188051513151747583742316552
    ⟨108, of_decide_eq_true rfl⟩ cert70 cert77
    (by decide +kernel) cert70Checked cert77Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert78 : Certificate 149 1467 991 :=
  (.reject ⟨759, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert78Checked : Certificate.checkMask projection candidates clauses
    624421205841224368901463575008761553935663104
    3639112637858782068250213334370981697818632
    cert78 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert68 : Certificate 149 1467 991 :=
  .split ⟨146, of_decide_eq_true rfl⟩ cert69
    cert78

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert68Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168107911741440
    3639112637858782068250213334370981697818632
    cert68 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047101876335320701918168107911741440
    3639112637858782068250213334370981697818632
    624421205841224368901463575008761553935663104
    92842093431981274634393086424964427721740296
    ⟨146, of_decide_eq_true rfl⟩ cert69 cert78
    (by decide +kernel) cert69Checked cert78Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert79 : Certificate 149 1467 991 :=
  (.reject ⟨653, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert79Checked : Certificate.checkMask projection candidates clauses
    535218230364013859474984193533396349033119744
    3639107320946798928586721719142740576440328
    cert79 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert67 : Certificate 149 1467 991 :=
  .split ⟨122, of_decide_eq_true rfl⟩ cert68
    cert79

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert67Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168107911741440
    3639107320946798928586721719142740576440328
    cert67 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047101876335320701918168107911741440
    3639107320946798928586721719142740576440328
    535218230364013859474984193533396349033119744
    3639112637858782068250213334370981697818632
    ⟨122, of_decide_eq_true rfl⟩ cert68 cert79
    (by decide +kernel) cert68Checked cert79Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert80 : Certificate 149 1467 991 :=
  (.reject ⟨700, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert80Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168107911745536
    3639107320946798928586721719142740576436232
    cert80 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert66 : Certificate 149 1467 991 :=
  .split ⟨12, of_decide_eq_true rfl⟩ cert67
    cert80

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert66Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168107911741440
    3639107320946798928586721719142740576436232
    cert66 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047101876335320701918168107911741440
    3639107320946798928586721719142740576436232
    535218225047101876335320701918168107911745536
    3639107320946798928586721719142740576440328
    ⟨12, of_decide_eq_true rfl⟩ cert67 cert80
    (by decide +kernel) cert67Checked cert80Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert81 : Certificate 149 1467 991 :=
  (.reject ⟨698, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert81Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168107911741448
    3639107320946798928586721719142740576436224
    cert81 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert65 : Certificate 149 1467 991 :=
  .split ⟨3, of_decide_eq_true rfl⟩ cert66
    cert81

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert65Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168107911741440
    3639107320946798928586721719142740576436224
    cert65 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047101876335320701918168107911741440
    3639107320946798928586721719142740576436224
    535218225047101876335320701918168107911741448
    3639107320946798928586721719142740576436232
    ⟨3, of_decide_eq_true rfl⟩ cert66 cert81
    (by decide +kernel) cert66Checked cert81Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert82 : Certificate 149 1467 991 :=
  (.reject ⟨553, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert82Checked : Certificate.checkMask projection candidates clauses
    535218225047183005973735308599863896916885504
    3639107320865669290172115037446951571292160
    cert82 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert64 : Certificate 149 1467 991 :=
  .split ⟨106, of_decide_eq_true rfl⟩ cert65
    cert82

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert64Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168107911741440
    3639107320865669290172115037446951571292160
    cert64 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047101876335320701918168107911741440
    3639107320865669290172115037446951571292160
    535218225047183005973735308599863896916885504
    3639107320946798928586721719142740576436224
    ⟨106, of_decide_eq_true rfl⟩ cert65 cert82
    (by decide +kernel) cert65Checked cert82Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert83 : Certificate 149 1467 991 :=
  (.reject ⟨538, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert83Checked : Certificate.checkMask projection candidates clauses
    535218225047102510160620816032868856263344128
    3639107320865035464872000922746203219689472
    cert83 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert63 : Certificate 149 1467 991 :=
  .split ⟨99, of_decide_eq_true rfl⟩ cert64
    cert83

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert63Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168107911741440
    3639107320865035464872000922746203219689472
    cert63 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047101876335320701918168107911741440
    3639107320865035464872000922746203219689472
    535218225047102510160620816032868856263344128
    3639107320865669290172115037446951571292160
    ⟨99, of_decide_eq_true rfl⟩ cert64 cert83
    (by decide +kernel) cert64Checked cert83Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert84 : Certificate 149 1467 991 :=
  (.reject ⟨543, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert84Checked : Certificate.checkMask projection candidates clauses
    535218225047106946937721614835774094724562944
    3639107320859964862471088005140216406867968
    cert84 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert62 : Certificate 149 1467 991 :=
  .split ⟨102, of_decide_eq_true rfl⟩ cert63
    cert84

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert62Checked : Certificate.checkMask projection candidates clauses
    535218225047101876335320701918168107911741440
    3639107320859964862471088005140216406867968
    cert62 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535218225047101876335320701918168107911741440
    3639107320859964862471088005140216406867968
    535218225047106946937721614835774094724562944
    3639107320865035464872000922746203219689472
    ⟨102, of_decide_eq_true rfl⟩ cert63 cert84
    (by decide +kernel) cert63Checked cert84Checked

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
