/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateTable.Data

/-! # Coverage certificate for the topology profiles -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert4 : Certificate 149 1467 991 :=
  (.reject ⟨924, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert4Checked : Certificate.checkMask projection candidates clauses
    0
    178406046658836715366901612024873934361985024
    cert4 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert6 : Certificate 149 1467 991 :=
  (.reject ⟨972, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert6Checked : Certificate.checkMask projection candidates clauses
    178405961588244985132285746181186892047843328
    356812008247081700499187358206060826409828352
    cert6 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch13 : Certificate 149 1467 991 :=
  (.split ⟨26, of_decide_eq_true rfl⟩
    (.split ⟨146, of_decide_eq_true rfl⟩
      (.split ⟨97, of_decide_eq_true rfl⟩
        (.split ⟨74, of_decide_eq_true rfl⟩
          (.split ⟨92, of_decide_eq_true rfl⟩
            (.split ⟨25, of_decide_eq_true rfl⟩
              (.split ⟨64, of_decide_eq_true rfl⟩
                (.split ⟨99, of_decide_eq_true rfl⟩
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
                                      (.accept ⟨0, of_decide_eq_true rfl⟩)
                                      (.accept ⟨4, of_decide_eq_true rfl⟩))
                                    (.reject ⟨616, of_decide_eq_true rfl⟩))
                                  (.reject ⟨506, of_decide_eq_true rfl⟩))
                                (.reject ⟨459, of_decide_eq_true rfl⟩))
                              (.reject ⟨192, of_decide_eq_true rfl⟩))
                            (.reject ⟨199, of_decide_eq_true rfl⟩))
                          (.split ⟨86, of_decide_eq_true rfl⟩
                            (.accept ⟨1, of_decide_eq_true rfl⟩)
                            (.accept ⟨5, of_decide_eq_true rfl⟩)))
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
                                    (.accept ⟨8, of_decide_eq_true rfl⟩)
                                    (.accept ⟨12, of_decide_eq_true rfl⟩))
                                  (.reject ⟨616, of_decide_eq_true rfl⟩))
                                (.reject ⟨506, of_decide_eq_true rfl⟩))
                              (.reject ⟨459, of_decide_eq_true rfl⟩))
                            (.reject ⟨192, of_decide_eq_true rfl⟩))
                          (.reject ⟨199, of_decide_eq_true rfl⟩))
                        (.split ⟨84, of_decide_eq_true rfl⟩
                          (.accept ⟨9, of_decide_eq_true rfl⟩)
                          (.accept ⟨13, of_decide_eq_true rfl⟩)))))
                  (.reject ⟨536, of_decide_eq_true rfl⟩))
                (.reject ⟨348, of_decide_eq_true rfl⟩))
              (.reject ⟨115, of_decide_eq_true rfl⟩))
            (.split ⟨102, of_decide_eq_true rfl⟩
              (.split ⟨99, of_decide_eq_true rfl⟩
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
                                        (.accept ⟨96, of_decide_eq_true rfl⟩)
                                        (.accept ⟨100, of_decide_eq_true rfl⟩))
                                      (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨169, of_decide_eq_true rfl⟩)
                                        (.accept ⟨173, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                    (.reject ⟨439, of_decide_eq_true rfl⟩))
                                  (.reject ⟨12, of_decide_eq_true rfl⟩))
                                (.split ⟨86, of_decide_eq_true rfl⟩
                                  (.reject ⟨455, of_decide_eq_true rfl⟩)
                                  (.split ⟨25, of_decide_eq_true rfl⟩
                                    (.split ⟨84, of_decide_eq_true rfl⟩
                                      (.accept ⟨104, of_decide_eq_true rfl⟩)
                                      (.accept ⟨108, of_decide_eq_true rfl⟩))
                                    (.split ⟨28, of_decide_eq_true rfl⟩
                                      (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨177, of_decide_eq_true rfl⟩)
                                        (.accept ⟨181, of_decide_eq_true rfl⟩))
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
                                        (.accept ⟨97, of_decide_eq_true rfl⟩)
                                        (.accept ⟨101, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨170, of_decide_eq_true rfl⟩)
                                        (.accept ⟨174, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                      (.reject ⟨12, of_decide_eq_true rfl⟩))
                                    (.split ⟨86, of_decide_eq_true rfl⟩
                                      (.reject ⟨455, of_decide_eq_true rfl⟩)
                                      (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨105, of_decide_eq_true rfl⟩)
                                        (.accept ⟨109, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨178, of_decide_eq_true rfl⟩)
                                        (.accept ⟨182, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                                  (.reject ⟨635, of_decide_eq_true rfl⟩))
                                (.reject ⟨622, of_decide_eq_true rfl⟩))
                              (.reject ⟨294, of_decide_eq_true rfl⟩))
                            (.reject ⟨594, of_decide_eq_true rfl⟩))
                          (.reject ⟨362, of_decide_eq_true rfl⟩))
                        (.reject ⟨177, of_decide_eq_true rfl⟩))
                      (.reject ⟨423, of_decide_eq_true rfl⟩))))
                (.reject ⟨538, of_decide_eq_true rfl⟩))
              (.reject ⟨495, of_decide_eq_true rfl⟩)))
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
                          (.split ⟨99, of_decide_eq_true rfl⟩
                            (.split ⟨87, of_decide_eq_true rfl⟩
                              (.split ⟨4, of_decide_eq_true rfl⟩
                                (.split ⟨84, of_decide_eq_true rfl⟩
                                  (.split ⟨86, of_decide_eq_true rfl⟩
                                    (.accept ⟨2, of_decide_eq_true rfl⟩)
                                    (.accept ⟨6, of_decide_eq_true rfl⟩))
                                  (.reject ⟨439, of_decide_eq_true rfl⟩))
                                (.reject ⟨12, of_decide_eq_true rfl⟩))
                              (.split ⟨86, of_decide_eq_true rfl⟩
                                (.reject ⟨455, of_decide_eq_true rfl⟩)
                                (.split ⟨84, of_decide_eq_true rfl⟩
                                  (.accept ⟨10, of_decide_eq_true rfl⟩)
                                  (.accept ⟨14, of_decide_eq_true rfl⟩))))
                            (.reject ⟨536, of_decide_eq_true rfl⟩))
                          (.reject ⟨348, of_decide_eq_true rfl⟩))
                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                      (.split ⟨64, of_decide_eq_true rfl⟩
                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                        (.split ⟨102, of_decide_eq_true rfl⟩
                          (.split ⟨99, of_decide_eq_true rfl⟩
                            (.split ⟨87, of_decide_eq_true rfl⟩
                              (.split ⟨4, of_decide_eq_true rfl⟩
                                (.split ⟨84, of_decide_eq_true rfl⟩
                                  (.split ⟨25, of_decide_eq_true rfl⟩
                                    (.split ⟨86, of_decide_eq_true rfl⟩
                                      (.accept ⟨98, of_decide_eq_true rfl⟩)
                                      (.accept ⟨102, of_decide_eq_true rfl⟩))
                                    (.split ⟨28, of_decide_eq_true rfl⟩
                                      (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨171, of_decide_eq_true rfl⟩)
                                        (.accept ⟨175, of_decide_eq_true rfl⟩))
                                      (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                  (.reject ⟨439, of_decide_eq_true rfl⟩))
                                (.reject ⟨12, of_decide_eq_true rfl⟩))
                              (.split ⟨86, of_decide_eq_true rfl⟩
                                (.reject ⟨455, of_decide_eq_true rfl⟩)
                                (.split ⟨25, of_decide_eq_true rfl⟩
                                  (.split ⟨84, of_decide_eq_true rfl⟩
                                    (.accept ⟨106, of_decide_eq_true rfl⟩)
                                    (.accept ⟨110, of_decide_eq_true rfl⟩))
                                  (.split ⟨28, of_decide_eq_true rfl⟩
                                    (.split ⟨84, of_decide_eq_true rfl⟩
                                      (.accept ⟨179, of_decide_eq_true rfl⟩)
                                      (.accept ⟨183, of_decide_eq_true rfl⟩))
                                    (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                            (.reject ⟨538, of_decide_eq_true rfl⟩))
                          (.reject ⟨495, of_decide_eq_true rfl⟩))))
                    (.reject ⟨616, of_decide_eq_true rfl⟩)))))
            (.reject ⟨506, of_decide_eq_true rfl⟩))
          (.reject ⟨523, of_decide_eq_true rfl⟩)))
      (.reject ⟨759, of_decide_eq_true rfl⟩))
    (.reject ⟨118, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch13Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3988086827145830821954374149364534558591140
    certificateBranch13 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch14 : Certificate 149 1467 991 :=
  (.split ⟨102, of_decide_eq_true rfl⟩
    (.reject ⟨553, of_decide_eq_true rfl⟩)
    (.split ⟨112, of_decide_eq_true rfl⟩
      (.reject ⟨554, of_decide_eq_true rfl⟩)
      (.split ⟨92, of_decide_eq_true rfl⟩
        (.split ⟨25, of_decide_eq_true rfl⟩
          (.split ⟨64, of_decide_eq_true rfl⟩
            (.split ⟨97, of_decide_eq_true rfl⟩
              (.split ⟨74, of_decide_eq_true rfl⟩
                (.split ⟨73, of_decide_eq_true rfl⟩
                  (.split ⟨38, of_decide_eq_true rfl⟩
                    (.split ⟨99, of_decide_eq_true rfl⟩
                      (.split ⟨82, of_decide_eq_true rfl⟩
                        (.split ⟨119, of_decide_eq_true rfl⟩
                          (.split ⟨111, of_decide_eq_true rfl⟩
                            (.split ⟨48, of_decide_eq_true rfl⟩
                              (.split ⟨117, of_decide_eq_true rfl⟩
                                (.split ⟨118, of_decide_eq_true rfl⟩
                                  (.split ⟨146, of_decide_eq_true rfl⟩
                                    (.split ⟨50, of_decide_eq_true rfl⟩
                                      (.split ⟨96, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨26, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨13, of_decide_eq_true rfl⟩
                                        (.split ⟨9, of_decide_eq_true rfl⟩
                                        (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨243, of_decide_eq_true rfl⟩)
                                        (.accept ⟨245, of_decide_eq_true rfl⟩))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨83, of_decide_eq_true rfl⟩))
                                        (.reject ⟨32, of_decide_eq_true rfl⟩))
                                        (.reject ⟨55, of_decide_eq_true rfl⟩))
                                        (.reject ⟨443, of_decide_eq_true rfl⟩))
                                        (.reject ⟨565, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨287, of_decide_eq_true rfl⟩)
                                        (.accept ⟨291, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨26, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨13, of_decide_eq_true rfl⟩
                                        (.split ⟨9, of_decide_eq_true rfl⟩
                                        (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨244, of_decide_eq_true rfl⟩)
                                        (.accept ⟨246, of_decide_eq_true rfl⟩))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨83, of_decide_eq_true rfl⟩))
                                        (.reject ⟨32, of_decide_eq_true rfl⟩))
                                        (.reject ⟨55, of_decide_eq_true rfl⟩))
                                        (.reject ⟨443, of_decide_eq_true rfl⟩))
                                        (.reject ⟨565, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨288, of_decide_eq_true rfl⟩)
                                        (.accept ⟨292, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨26, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨13, of_decide_eq_true rfl⟩
                                        (.split ⟨9, of_decide_eq_true rfl⟩
                                        (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨247, of_decide_eq_true rfl⟩)
                                        (.accept ⟨249, of_decide_eq_true rfl⟩))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨83, of_decide_eq_true rfl⟩))
                                        (.reject ⟨32, of_decide_eq_true rfl⟩))
                                        (.reject ⟨55, of_decide_eq_true rfl⟩))
                                        (.reject ⟨443, of_decide_eq_true rfl⟩))
                                        (.reject ⟨565, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨293, of_decide_eq_true rfl⟩)
                                        (.accept ⟨295, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨26, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨13, of_decide_eq_true rfl⟩
                                        (.split ⟨9, of_decide_eq_true rfl⟩
                                        (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨248, of_decide_eq_true rfl⟩)
                                        (.accept ⟨250, of_decide_eq_true rfl⟩))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨83, of_decide_eq_true rfl⟩))
                                        (.reject ⟨32, of_decide_eq_true rfl⟩))
                                        (.reject ⟨55, of_decide_eq_true rfl⟩))
                                        (.reject ⟨443, of_decide_eq_true rfl⟩))
                                        (.reject ⟨565, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨294, of_decide_eq_true rfl⟩)
                                        (.accept ⟨296, of_decide_eq_true rfl⟩))))))
                                        (.reject ⟨13, of_decide_eq_true rfl⟩))
                                        (.reject ⟨518, of_decide_eq_true rfl⟩))
                                      (.reject ⟨302, of_decide_eq_true rfl⟩))
                                    (.split ⟨86, of_decide_eq_true rfl⟩
                                      (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨26, of_decide_eq_true rfl⟩
                                        (.reject ⟨759, of_decide_eq_true rfl⟩)
                                        (.split ⟨34, of_decide_eq_true rfl⟩
                                        (.reject ⟨760, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨289, of_decide_eq_true rfl⟩)
                                        (.accept ⟨290, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                      (.reject ⟨453, of_decide_eq_true rfl⟩)))
                                  (.reject ⟨635, of_decide_eq_true rfl⟩))
                                (.reject ⟨622, of_decide_eq_true rfl⟩))
                              (.reject ⟨294, of_decide_eq_true rfl⟩))
                            (.reject ⟨594, of_decide_eq_true rfl⟩))
                          (.reject ⟨561, of_decide_eq_true rfl⟩))
                        (.reject ⟨555, of_decide_eq_true rfl⟩))
                      (.reject ⟨536, of_decide_eq_true rfl⟩))
                    (.reject ⟨175, of_decide_eq_true rfl⟩))
                  (.reject ⟨363, of_decide_eq_true rfl⟩))
                (.reject ⟨366, of_decide_eq_true rfl⟩))
              (.reject ⟨526, of_decide_eq_true rfl⟩))
            (.reject ⟨348, of_decide_eq_true rfl⟩))
          (.reject ⟨115, of_decide_eq_true rfl⟩))
        (.split ⟨26, of_decide_eq_true rfl⟩
          (.reject ⟨495, of_decide_eq_true rfl⟩)
          (.split ⟨146, of_decide_eq_true rfl⟩
            (.split ⟨38, of_decide_eq_true rfl⟩
              (.split ⟨50, of_decide_eq_true rfl⟩
                (.split ⟨96, of_decide_eq_true rfl⟩
                  (.split ⟨4, of_decide_eq_true rfl⟩
                    (.split ⟨97, of_decide_eq_true rfl⟩
                      (.split ⟨74, of_decide_eq_true rfl⟩
                        (.split ⟨73, of_decide_eq_true rfl⟩
                          (.split ⟨82, of_decide_eq_true rfl⟩
                            (.split ⟨111, of_decide_eq_true rfl⟩
                              (.split ⟨48, of_decide_eq_true rfl⟩
                                (.split ⟨117, of_decide_eq_true rfl⟩
                                  (.split ⟨118, of_decide_eq_true rfl⟩
                                    (.split ⟨99, of_decide_eq_true rfl⟩
                                      (.split ⟨119, of_decide_eq_true rfl⟩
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
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨315, of_decide_eq_true rfl⟩)
                                        (.accept ⟨323, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨371, of_decide_eq_true rfl⟩)
                                        (.accept ⟨379, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨327, of_decide_eq_true rfl⟩)
                                        (.accept ⟨331, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨383, of_decide_eq_true rfl⟩)
                                        (.accept ⟨387, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨347, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨490, of_decide_eq_true rfl⟩)
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨316, of_decide_eq_true rfl⟩)
                                        (.accept ⟨324, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨372, of_decide_eq_true rfl⟩)
                                        (.accept ⟨380, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨328, of_decide_eq_true rfl⟩)
                                        (.accept ⟨332, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨384, of_decide_eq_true rfl⟩)
                                        (.accept ⟨388, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))))
                                        (.reject ⟨558, of_decide_eq_true rfl⟩))
                                      (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨536, of_decide_eq_true rfl⟩)
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨537, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨427, of_decide_eq_true rfl⟩)
                                        (.accept ⟨433, of_decide_eq_true rfl⟩))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨436, of_decide_eq_true rfl⟩)
                                        (.accept ⟨441, of_decide_eq_true rfl⟩))))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))
                                    (.reject ⟨635, of_decide_eq_true rfl⟩))
                                  (.reject ⟨622, of_decide_eq_true rfl⟩))
                                (.reject ⟨294, of_decide_eq_true rfl⟩))
                              (.reject ⟨594, of_decide_eq_true rfl⟩))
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
                              (.split ⟨94, of_decide_eq_true rfl⟩
                                (.split ⟨89, of_decide_eq_true rfl⟩
                                  (.reject ⟨525, of_decide_eq_true rfl⟩)
                                  (.split ⟨100, of_decide_eq_true rfl⟩
                                    (.split ⟨115, of_decide_eq_true rfl⟩
                                      (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨119, of_decide_eq_true rfl⟩
                                        (.split ⟨111, of_decide_eq_true rfl⟩
                                        (.split ⟨48, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨317, of_decide_eq_true rfl⟩)
                                        (.accept ⟨325, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨373, of_decide_eq_true rfl⟩)
                                        (.accept ⟨381, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨329, of_decide_eq_true rfl⟩)
                                        (.accept ⟨333, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨385, of_decide_eq_true rfl⟩)
                                        (.accept ⟨389, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨294, of_decide_eq_true rfl⟩))
                                        (.reject ⟨594, of_decide_eq_true rfl⟩))
                                        (.reject ⟨558, of_decide_eq_true rfl⟩))
                                        (.reject ⟨552, of_decide_eq_true rfl⟩))
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨536, of_decide_eq_true rfl⟩)
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨428, of_decide_eq_true rfl⟩)
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨434, of_decide_eq_true rfl⟩)
                                        (.accept ⟨437, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.reject ⟨439, of_decide_eq_true rfl⟩)
                                        (.accept ⟨442, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))
                                      (.reject ⟨616, of_decide_eq_true rfl⟩))
                                    (.reject ⟨541, of_decide_eq_true rfl⟩)))
                                (.reject ⟨506, of_decide_eq_true rfl⟩))))
                          (.reject ⟨191, of_decide_eq_true rfl⟩))))
                    (.reject ⟨13, of_decide_eq_true rfl⟩))
                  (.reject ⟨518, of_decide_eq_true rfl⟩))
                (.reject ⟨302, of_decide_eq_true rfl⟩))
              (.reject ⟨169, of_decide_eq_true rfl⟩))
            (.split ⟨34, of_decide_eq_true rfl⟩
              (.reject ⟨760, of_decide_eq_true rfl⟩)
              (.split ⟨97, of_decide_eq_true rfl⟩
                (.split ⟨74, of_decide_eq_true rfl⟩
                  (.split ⟨73, of_decide_eq_true rfl⟩
                    (.split ⟨38, of_decide_eq_true rfl⟩
                      (.split ⟨86, of_decide_eq_true rfl⟩
                        (.split ⟨87, of_decide_eq_true rfl⟩
                          (.split ⟨4, of_decide_eq_true rfl⟩
                            (.split ⟨84, of_decide_eq_true rfl⟩
                              (.split ⟨82, of_decide_eq_true rfl⟩
                                (.split ⟨111, of_decide_eq_true rfl⟩
                                  (.split ⟨48, of_decide_eq_true rfl⟩
                                    (.split ⟨117, of_decide_eq_true rfl⟩
                                      (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨119, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨319, of_decide_eq_true rfl⟩)
                                        (.accept ⟨375, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨347, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨490, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨320, of_decide_eq_true rfl⟩)
                                        (.accept ⟨376, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨558, of_decide_eq_true rfl⟩))
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨536, of_decide_eq_true rfl⟩)
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨537, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.accept ⟨430, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                      (.reject ⟨622, of_decide_eq_true rfl⟩))
                                    (.reject ⟨294, of_decide_eq_true rfl⟩))
                                  (.reject ⟨594, of_decide_eq_true rfl⟩))
                                (.reject ⟨556, of_decide_eq_true rfl⟩))
                              (.reject ⟨439, of_decide_eq_true rfl⟩))
                            (.reject ⟨12, of_decide_eq_true rfl⟩))
                          (.reject ⟨455, of_decide_eq_true rfl⟩))
                        (.reject ⟨453, of_decide_eq_true rfl⟩))
                      (.reject ⟨175, of_decide_eq_true rfl⟩))
                    (.reject ⟨363, of_decide_eq_true rfl⟩))
                  (.reject ⟨366, of_decide_eq_true rfl⟩))
                (.split ⟨64, of_decide_eq_true rfl⟩
                  (.reject ⟨493, of_decide_eq_true rfl⟩)
                  (.split ⟨39, of_decide_eq_true rfl⟩
                    (.split ⟨41, of_decide_eq_true rfl⟩
                      (.reject ⟨347, of_decide_eq_true rfl⟩)
                      (.split ⟨40, of_decide_eq_true rfl⟩
                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                        (.split ⟨94, of_decide_eq_true rfl⟩
                          (.split ⟨89, of_decide_eq_true rfl⟩
                            (.reject ⟨525, of_decide_eq_true rfl⟩)
                            (.split ⟨100, of_decide_eq_true rfl⟩
                              (.split ⟨115, of_decide_eq_true rfl⟩
                                (.split ⟨86, of_decide_eq_true rfl⟩
                                  (.split ⟨87, of_decide_eq_true rfl⟩
                                    (.split ⟨4, of_decide_eq_true rfl⟩
                                      (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨119, of_decide_eq_true rfl⟩
                                        (.split ⟨111, of_decide_eq_true rfl⟩
                                        (.split ⟨48, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨321, of_decide_eq_true rfl⟩)
                                        (.accept ⟨377, of_decide_eq_true rfl⟩))
                                        (.reject ⟨294, of_decide_eq_true rfl⟩))
                                        (.reject ⟨594, of_decide_eq_true rfl⟩))
                                        (.reject ⟨558, of_decide_eq_true rfl⟩))
                                        (.reject ⟨175, of_decide_eq_true rfl⟩))
                                        (.reject ⟨552, of_decide_eq_true rfl⟩))
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨536, of_decide_eq_true rfl⟩)
                                        (.accept ⟨431, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                      (.reject ⟨12, of_decide_eq_true rfl⟩))
                                    (.reject ⟨455, of_decide_eq_true rfl⟩))
                                  (.split ⟨4, of_decide_eq_true rfl⟩
                                    (.reject ⟨451, of_decide_eq_true rfl⟩)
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
                                        (.split ⟨62, of_decide_eq_true rfl⟩
                                        (.reject ⟨335, of_decide_eq_true rfl⟩)
                                        (.split ⟨103, of_decide_eq_true rfl⟩
                                        (.reject ⟨343, of_decide_eq_true rfl⟩)
                                        (.split ⟨114, of_decide_eq_true rfl⟩
                                        (.reject ⟨344, of_decide_eq_true rfl⟩)
                                        (.split ⟨30, of_decide_eq_true rfl⟩
                                        (.reject ⟨442, of_decide_eq_true rfl⟩)
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.reject ⟨443, of_decide_eq_true rfl⟩)
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.reject ⟨454, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨536, of_decide_eq_true rfl⟩)
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨10, of_decide_eq_true rfl⟩
                                        (.reject ⟨564, of_decide_eq_true rfl⟩)
                                        (.split ⟨110, of_decide_eq_true rfl⟩
                                        (.reject ⟨34, of_decide_eq_true rfl⟩)
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.reject ⟨567, of_decide_eq_true rfl⟩)
                                        (.split ⟨37, of_decide_eq_true rfl⟩
                                        (.reject ⟨614, of_decide_eq_true rfl⟩)
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨439, of_decide_eq_true rfl⟩)
                                        (.accept ⟨444, of_decide_eq_true rfl⟩))))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))))))))))))))))
                                (.reject ⟨616, of_decide_eq_true rfl⟩))
                              (.reject ⟨541, of_decide_eq_true rfl⟩)))
                          (.reject ⟨506, of_decide_eq_true rfl⟩))))
                    (.reject ⟨191, of_decide_eq_true rfl⟩))))))))))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch14Checked : Certificate.checkMask projection candidates clauses
    535217884764816085035271845225256465148674048
    3988086827064701183539767467668745553447076
    certificateBranch14 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch12 : Certificate 149 1467 991 :=
  .split ⟨106, of_decide_eq_true rfl⟩ certificateBranch13
    certificateBranch14

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch12Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3988086827064701183539767467668745553447076
    certificateBranch12 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3988086827064701183539767467668745553447076
    535217884764816085035271845225256465148674048
    3988086827145830821954374149364534558591140
    ⟨106, of_decide_eq_true rfl⟩ certificateBranch13 certificateBranch14
    (by decide +kernel) certificateBranch13Checked certificateBranch14Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch15 : Certificate 149 1467 991 :=
  (.reject ⟨742, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch15Checked : Certificate.checkMask projection candidates clauses
    535566333908461996383443734141570806792060928
    3639637683337660196953271869658614904916132
    certificateBranch15 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch11 : Certificate 149 1467 991 :=
  .split ⟨138, of_decide_eq_true rfl⟩ certificateBranch12
    certificateBranch15

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch11Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639637683337660196953271869658614904916132
    certificateBranch11 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639637683337660196953271869658614904916132
    535566333908461996383443734141570806792060928
    3988086827064701183539767467668745553447076
    ⟨138, of_decide_eq_true rfl⟩ certificateBranch12 certificateBranch15
    (by decide +kernel) certificateBranch12Checked certificateBranch15Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch16 : Certificate 149 1467 991 :=
  (.reject ⟨358, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch16Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396861960910043545788743680
    3639637683337660196948549503175745259702436
    certificateBranch16 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch10 : Certificate 149 1467 991 :=
  .split ⟨72, of_decide_eq_true rfl⟩ certificateBranch11
    certificateBranch16

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch10Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639637683337660196948549503175745259702436
    certificateBranch10 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639637683337660196948549503175745259702436
    535217884764734955396861960910043545788743680
    3639637683337660196953271869658614904916132
    ⟨72, of_decide_eq_true rfl⟩ certificateBranch11 certificateBranch16
    (by decide +kernel) certificateBranch11Checked certificateBranch16Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch17 : Certificate 149 1467 991 :=
  (.reject ⟨384, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch17Checked : Certificate.checkMask projection candidates clauses
    535217884764734955397159469998464333437206528
    3639637683337660196646318048272087966025892
    certificateBranch17 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch9 : Certificate 149 1467 991 :=
  .split ⟨78, of_decide_eq_true rfl⟩ certificateBranch10
    certificateBranch17

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch9Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639637683337660196646318048272087966025892
    certificateBranch9 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639637683337660196646318048272087966025892
    535217884764734955397159469998464333437206528
    3639637683337660196948549503175745259702436
    ⟨78, of_decide_eq_true rfl⟩ certificateBranch10 certificateBranch17
    (by decide +kernel) certificateBranch10Checked certificateBranch17Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch18 : Certificate 149 1467 991 :=
  (.reject ⟨659, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch18Checked : Certificate.checkMask projection candidates clauses
    535217895398558921676184221774017158386286592
    3639627049513693917319334817815605723269284
    certificateBranch18 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch8 : Certificate 149 1467 991 :=
  .split ⟨123, of_decide_eq_true rfl⟩ certificateBranch9
    certificateBranch18

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch8Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639627049513693917319334817815605723269284
    certificateBranch8 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639627049513693917319334817815605723269284
    535217895398558921676184221774017158386286592
    3639637683337660196646318048272087966025892
    ⟨123, of_decide_eq_true rfl⟩ certificateBranch9 certificateBranch18
    (by decide +kernel) certificateBranch9Checked certificateBranch18Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch19 : Certificate 149 1467 991 :=
  (.reject ⟨654, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch19Checked : Certificate.checkMask projection candidates clauses
    535217890081646938536520730158788917264908288
    3639621732601710777655843202587364601890980
    certificateBranch19 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch7 : Certificate 149 1467 991 :=
  .split ⟨122, of_decide_eq_true rfl⟩ certificateBranch8
    certificateBranch19

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch7Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639621732601710777655843202587364601890980
    certificateBranch7 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639621732601710777655843202587364601890980
    535217890081646938536520730158788917264908288
    3639627049513693917319334817815605723269284
    ⟨122, of_decide_eq_true rfl⟩ certificateBranch8 certificateBranch19
    (by decide +kernel) certificateBranch8Checked certificateBranch19Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch20 : Certificate 149 1467 991 :=
  (.reject ⟨639, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch20Checked : Certificate.checkMask projection candidates clauses
    535217886093962951181773111447367736423874560
    3639620403373714992739970298780304321546404
    certificateBranch20 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch6 : Certificate 149 1467 991 :=
  .split ⟨120, of_decide_eq_true rfl⟩ certificateBranch7
    certificateBranch20

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch6Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639620403373714992739970298780304321546404
    certificateBranch6 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639620403373714992739970298780304321546404
    535217886093962951181773111447367736423874560
    3639621732601710777655843202587364601890980
    ⟨120, of_decide_eq_true rfl⟩ certificateBranch7 certificateBranch20
    (by decide +kernel) certificateBranch7Checked certificateBranch20Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch21 : Certificate 149 1467 991 :=
  (.reject ⟨546, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch21Checked : Certificate.checkMask projection candidates clauses
    535217884764755237806460890213984623394816000
    3639620403353432583136318628356357070260388
    certificateBranch21 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch5 : Certificate 149 1467 991 :=
  .split ⟨104, of_decide_eq_true rfl⟩ certificateBranch6
    certificateBranch21

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch5Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639620403353432583136318628356357070260388
    certificateBranch5 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639620403353432583136318628356357070260388
    535217884764755237806460890213984623394816000
    3639620403373714992739970298780304321546404
    ⟨104, of_decide_eq_true rfl⟩ certificateBranch6 certificateBranch21
    (by decide +kernel) certificateBranch6Checked certificateBranch21Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch22 : Certificate 149 1467 991 :=
  (.reject ⟨28, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch22Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143530112
    3639620403353432583136318628356357070260260
    certificateBranch22 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch4 : Certificate 149 1467 991 :=
  .split ⟨7, of_decide_eq_true rfl⟩ certificateBranch5
    certificateBranch22

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch4Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639620403353432583136318628356357070260260
    certificateBranch4 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639620403353432583136318628356357070260260
    535217884764734955396857238543560676143530112
    3639620403353432583136318628356357070260388
    ⟨7, of_decide_eq_true rfl⟩ certificateBranch5 certificateBranch22
    (by decide +kernel) certificateBranch5Checked certificateBranch22Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch23 : Certificate 149 1467 991 :=
  (.reject ⟨532, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch23Checked : Certificate.checkMask projection candidates clauses
    535217884764735272309507295600911050319331328
    3639620403353115670486261571005982894458916
    certificateBranch23 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch3 : Certificate 149 1467 991 :=
  .split ⟨98, of_decide_eq_true rfl⟩ certificateBranch4
    certificateBranch23

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch3Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639620403353115670486261571005982894458916
    certificateBranch3 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639620403353115670486261571005982894458916
    535217884764735272309507295600911050319331328
    3639620403353432583136318628356357070260260
    ⟨98, of_decide_eq_true rfl⟩ certificateBranch4 certificateBranch23
    (by decide +kernel) certificateBranch4Checked certificateBranch23Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch24 : Certificate 149 1467 991 :=
  (.reject ⟨341, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch24Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857240849403685357223936
    3639620403353115670486259265162973680764964
    certificateBranch24 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch2 : Certificate 149 1467 991 :=
  .split ⟨61, of_decide_eq_true rfl⟩ certificateBranch3
    certificateBranch24

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch2Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639620403353115670486259265162973680764964
    certificateBranch2 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639620403353115670486259265162973680764964
    535217884764734955396857240849403685357223936
    3639620403353115670486261571005982894458916
    ⟨61, of_decide_eq_true rfl⟩ certificateBranch3 certificateBranch24
    (by decide +kernel) certificateBranch3Checked certificateBranch24Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch25 : Certificate 149 1467 991 :=
  (.reject ⟨151, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch25Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676680400896
    3639620403353115670486259265162973143894052
    certificateBranch25 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch1 : Certificate 149 1467 991 :=
  .split ⟨29, of_decide_eq_true rfl⟩ certificateBranch2
    certificateBranch25

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch1Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639620403353115670486259265162973143894052
    certificateBranch1 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639620403353115670486259265162973143894052
    535217884764734955396857238543560676680400896
    3639620403353115670486259265162973680764964
    ⟨29, of_decide_eq_true rfl⟩ certificateBranch2 certificateBranch25
    (by decide +kernel) certificateBranch2Checked certificateBranch25Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch26 : Certificate 149 1467 991 :=
  (.reject ⟨0, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch26Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529988
    3639620403353115670486259265162973143894048
    certificateBranch26 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert44 : Certificate 149 1467 991 :=
  .split ⟨2, of_decide_eq_true rfl⟩ certificateBranch1
    certificateBranch26

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert44Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676143529984
    3639620403353115670486259265162973143894048
    cert44 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676143529984
    3639620403353115670486259265162973143894048
    535217884764734955396857238543560676143529988
    3639620403353115670486259265162973143894052
    ⟨2, of_decide_eq_true rfl⟩ certificateBranch1 certificateBranch26
    (by decide +kernel) certificateBranch1Checked certificateBranch26Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch28 : Certificate 149 1467 991 :=
  (.split ⟨38, of_decide_eq_true rfl⟩
    (.split ⟨17, of_decide_eq_true rfl⟩
      (.split ⟨78, of_decide_eq_true rfl⟩
        (.split ⟨50, of_decide_eq_true rfl⟩
          (.split ⟨72, of_decide_eq_true rfl⟩
            (.split ⟨96, of_decide_eq_true rfl⟩
              (.split ⟨4, of_decide_eq_true rfl⟩
                (.split ⟨138, of_decide_eq_true rfl⟩
                  (.split ⟨98, of_decide_eq_true rfl⟩
                    (.split ⟨7, of_decide_eq_true rfl⟩
                      (.split ⟨87, of_decide_eq_true rfl⟩
                        (.split ⟨29, of_decide_eq_true rfl⟩
                          (.split ⟨84, of_decide_eq_true rfl⟩
                            (.split ⟨120, of_decide_eq_true rfl⟩
                              (.split ⟨122, of_decide_eq_true rfl⟩
                                (.split ⟨97, of_decide_eq_true rfl⟩
                                  (.split ⟨74, of_decide_eq_true rfl⟩
                                    (.split ⟨92, of_decide_eq_true rfl⟩
                                      (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨16, of_decide_eq_true rfl⟩)
                                        (.accept ⟨24, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨17, of_decide_eq_true rfl⟩)
                                        (.accept ⟨25, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨536, of_decide_eq_true rfl⟩))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                                      (.split ⟨102, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨112, of_decide_eq_true rfl⟩)
                                        (.accept ⟨116, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨185, of_decide_eq_true rfl⟩)
                                        (.accept ⟨189, of_decide_eq_true rfl⟩))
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
                                        (.accept ⟨113, of_decide_eq_true rfl⟩)
                                        (.accept ⟨117, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨186, of_decide_eq_true rfl⟩)
                                        (.accept ⟨190, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨622, of_decide_eq_true rfl⟩))
                                        (.reject ⟨594, of_decide_eq_true rfl⟩))
                                        (.reject ⟨362, of_decide_eq_true rfl⟩))
                                        (.reject ⟨423, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨538, of_decide_eq_true rfl⟩))
                                        (.reject ⟨495, of_decide_eq_true rfl⟩)))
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
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨18, of_decide_eq_true rfl⟩)
                                        (.accept ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨536, of_decide_eq_true rfl⟩))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨102, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨114, of_decide_eq_true rfl⟩)
                                        (.accept ⟨118, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨187, of_decide_eq_true rfl⟩)
                                        (.accept ⟨191, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨538, of_decide_eq_true rfl⟩))
                                        (.reject ⟨495, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩)))))
                                      (.reject ⟨506, of_decide_eq_true rfl⟩))
                                    (.reject ⟨523, of_decide_eq_true rfl⟩)))
                                (.reject ⟨655, of_decide_eq_true rfl⟩))
                              (.reject ⟨642, of_decide_eq_true rfl⟩))
                            (.reject ⟨439, of_decide_eq_true rfl⟩))
                          (.reject ⟨153, of_decide_eq_true rfl⟩))
                        (.reject ⟨138, of_decide_eq_true rfl⟩))
                      (.reject ⟨28, of_decide_eq_true rfl⟩))
                    (.split ⟨92, of_decide_eq_true rfl⟩
                      (.split ⟨25, of_decide_eq_true rfl⟩
                        (.split ⟨64, of_decide_eq_true rfl⟩
                          (.split ⟨99, of_decide_eq_true rfl⟩
                            (.split ⟨97, of_decide_eq_true rfl⟩
                              (.split ⟨74, of_decide_eq_true rfl⟩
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
                                        (.accept ⟨32, of_decide_eq_true rfl⟩)
                                        (.accept ⟨40, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨64, of_decide_eq_true rfl⟩)
                                        (.accept ⟨72, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨48, of_decide_eq_true rfl⟩)
                                        (.accept ⟨56, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨80, of_decide_eq_true rfl⟩)
                                        (.accept ⟨88, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                      (.reject ⟨192, of_decide_eq_true rfl⟩))
                                    (.reject ⟨199, of_decide_eq_true rfl⟩))
                                  (.split ⟨87, of_decide_eq_true rfl⟩
                                    (.split ⟨84, of_decide_eq_true rfl⟩
                                      (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨33, of_decide_eq_true rfl⟩)
                                        (.accept ⟨41, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨65, of_decide_eq_true rfl⟩)
                                        (.accept ⟨73, of_decide_eq_true rfl⟩)))
                                      (.reject ⟨439, of_decide_eq_true rfl⟩))
                                    (.split ⟨86, of_decide_eq_true rfl⟩
                                      (.reject ⟨455, of_decide_eq_true rfl⟩)
                                      (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨49, of_decide_eq_true rfl⟩)
                                        (.accept ⟨57, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨81, of_decide_eq_true rfl⟩)
                                        (.accept ⟨89, of_decide_eq_true rfl⟩))))))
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
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨34, of_decide_eq_true rfl⟩)
                                        (.accept ⟨42, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨66, of_decide_eq_true rfl⟩)
                                        (.accept ⟨74, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨50, of_decide_eq_true rfl⟩)
                                        (.accept ⟨58, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨82, of_decide_eq_true rfl⟩)
                                        (.accept ⟨90, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩)))))
                                  (.reject ⟨506, of_decide_eq_true rfl⟩))
                                (.reject ⟨523, of_decide_eq_true rfl⟩)))
                            (.reject ⟨536, of_decide_eq_true rfl⟩))
                          (.reject ⟨348, of_decide_eq_true rfl⟩))
                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                      (.split ⟨102, of_decide_eq_true rfl⟩
                        (.split ⟨99, of_decide_eq_true rfl⟩
                          (.split ⟨97, of_decide_eq_true rfl⟩
                            (.split ⟨74, of_decide_eq_true rfl⟩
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
                                        (.accept ⟨120, of_decide_eq_true rfl⟩)
                                        (.accept ⟨127, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨141, of_decide_eq_true rfl⟩)
                                        (.accept ⟨148, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨193, of_decide_eq_true rfl⟩)
                                        (.accept ⟨200, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨215, of_decide_eq_true rfl⟩)
                                        (.accept ⟨222, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨134, of_decide_eq_true rfl⟩)
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨155, of_decide_eq_true rfl⟩)
                                        (.accept ⟨162, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨207, of_decide_eq_true rfl⟩)
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨229, of_decide_eq_true rfl⟩)
                                        (.accept ⟨236, of_decide_eq_true rfl⟩)))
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
                                        (.accept ⟨121, of_decide_eq_true rfl⟩)
                                        (.accept ⟨128, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨142, of_decide_eq_true rfl⟩)
                                        (.accept ⟨149, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨194, of_decide_eq_true rfl⟩)
                                        (.accept ⟨201, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨216, of_decide_eq_true rfl⟩)
                                        (.accept ⟨223, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨135, of_decide_eq_true rfl⟩)
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨156, of_decide_eq_true rfl⟩)
                                        (.accept ⟨163, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨208, of_decide_eq_true rfl⟩)
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨230, of_decide_eq_true rfl⟩)
                                        (.accept ⟨237, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨622, of_decide_eq_true rfl⟩))
                                        (.reject ⟨594, of_decide_eq_true rfl⟩))
                                      (.reject ⟨362, of_decide_eq_true rfl⟩))
                                    (.reject ⟨423, of_decide_eq_true rfl⟩))))
                              (.reject ⟨366, of_decide_eq_true rfl⟩))
                            (.split ⟨64, of_decide_eq_true rfl⟩
                              (.reject ⟨493, of_decide_eq_true rfl⟩)
                              (.split ⟨39, of_decide_eq_true rfl⟩
                                (.split ⟨41, of_decide_eq_true rfl⟩
                                  (.reject ⟨347, of_decide_eq_true rfl⟩)
                                  (.split ⟨40, of_decide_eq_true rfl⟩
                                    (.reject ⟨199, of_decide_eq_true rfl⟩)
                                    (.split ⟨94, of_decide_eq_true rfl⟩
                                      (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.reject ⟨525, of_decide_eq_true rfl⟩)
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨122, of_decide_eq_true rfl⟩)
                                        (.accept ⟨129, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨143, of_decide_eq_true rfl⟩)
                                        (.accept ⟨150, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨195, of_decide_eq_true rfl⟩)
                                        (.accept ⟨202, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨217, of_decide_eq_true rfl⟩)
                                        (.accept ⟨224, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨136, of_decide_eq_true rfl⟩)
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨157, of_decide_eq_true rfl⟩)
                                        (.accept ⟨164, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨209, of_decide_eq_true rfl⟩)
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨231, of_decide_eq_true rfl⟩)
                                        (.accept ⟨238, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩)))
                                      (.reject ⟨506, of_decide_eq_true rfl⟩))))
                                (.reject ⟨191, of_decide_eq_true rfl⟩))))
                          (.reject ⟨538, of_decide_eq_true rfl⟩))
                        (.reject ⟨495, of_decide_eq_true rfl⟩))))
                  (.reject ⟨743, of_decide_eq_true rfl⟩))
                (.reject ⟨13, of_decide_eq_true rfl⟩))
              (.reject ⟨511, of_decide_eq_true rfl⟩))
            (.reject ⟨358, of_decide_eq_true rfl⟩))
          (.reject ⟨300, of_decide_eq_true rfl⟩))
        (.reject ⟨384, of_decide_eq_true rfl⟩))
      (.reject ⟨131, of_decide_eq_true rfl⟩))
    (.reject ⟨123, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch28Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676277747712
    92842611831380704154370722268190165325318176
    certificateBranch28 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch29 : Certificate 149 1467 991 :=
  (.split ⟨51, of_decide_eq_true rfl⟩
    (.reject ⟨660, of_decide_eq_true rfl⟩)
    (.split ⟨100, of_decide_eq_true rfl⟩
      (.reject ⟨661, of_decide_eq_true rfl⟩)
      (.split ⟨92, of_decide_eq_true rfl⟩
        (.split ⟨25, of_decide_eq_true rfl⟩
          (.split ⟨64, of_decide_eq_true rfl⟩
            (.split ⟨72, of_decide_eq_true rfl⟩
              (.split ⟨99, of_decide_eq_true rfl⟩
                (.split ⟨138, of_decide_eq_true rfl⟩
                  (.split ⟨98, of_decide_eq_true rfl⟩
                    (.split ⟨7, of_decide_eq_true rfl⟩
                      (.split ⟨87, of_decide_eq_true rfl⟩
                        (.split ⟨4, of_decide_eq_true rfl⟩
                          (.split ⟨29, of_decide_eq_true rfl⟩
                            (.split ⟨84, of_decide_eq_true rfl⟩
                              (.split ⟨120, of_decide_eq_true rfl⟩
                                (.split ⟨122, of_decide_eq_true rfl⟩
                                  (.split ⟨97, of_decide_eq_true rfl⟩
                                    (.split ⟨74, of_decide_eq_true rfl⟩
                                      (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨20, of_decide_eq_true rfl⟩)
                                        (.accept ⟨28, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨21, of_decide_eq_true rfl⟩)
                                        (.accept ⟨29, of_decide_eq_true rfl⟩)))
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
                                        (.accept ⟨22, of_decide_eq_true rfl⟩)
                                        (.accept ⟨30, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨198, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                      (.reject ⟨523, of_decide_eq_true rfl⟩)))
                                  (.reject ⟨655, of_decide_eq_true rfl⟩))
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
                                        (.accept ⟨36, of_decide_eq_true rfl⟩)
                                        (.accept ⟨44, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨68, of_decide_eq_true rfl⟩)
                                        (.accept ⟨76, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                      (.reject ⟨459, of_decide_eq_true rfl⟩))
                                    (.reject ⟨192, of_decide_eq_true rfl⟩))
                                  (.reject ⟨199, of_decide_eq_true rfl⟩))
                                (.split ⟨7, of_decide_eq_true rfl⟩
                                  (.split ⟨86, of_decide_eq_true rfl⟩
                                    (.accept ⟨37, of_decide_eq_true rfl⟩)
                                    (.accept ⟨45, of_decide_eq_true rfl⟩))
                                  (.split ⟨17, of_decide_eq_true rfl⟩
                                    (.split ⟨38, of_decide_eq_true rfl⟩
                                      (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨69, of_decide_eq_true rfl⟩)
                                        (.accept ⟨77, of_decide_eq_true rfl⟩))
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
                                        (.accept ⟨52, of_decide_eq_true rfl⟩)
                                        (.accept ⟨60, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨84, of_decide_eq_true rfl⟩)
                                        (.accept ⟨92, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                      (.reject ⟨506, of_decide_eq_true rfl⟩))
                                    (.reject ⟨459, of_decide_eq_true rfl⟩))
                                  (.reject ⟨192, of_decide_eq_true rfl⟩))
                                (.reject ⟨199, of_decide_eq_true rfl⟩))
                              (.split ⟨7, of_decide_eq_true rfl⟩
                                (.split ⟨84, of_decide_eq_true rfl⟩
                                  (.accept ⟨53, of_decide_eq_true rfl⟩)
                                  (.accept ⟨61, of_decide_eq_true rfl⟩))
                                (.split ⟨17, of_decide_eq_true rfl⟩
                                  (.split ⟨38, of_decide_eq_true rfl⟩
                                    (.split ⟨84, of_decide_eq_true rfl⟩
                                      (.accept ⟨85, of_decide_eq_true rfl⟩)
                                      (.accept ⟨93, of_decide_eq_true rfl⟩))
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
                                        (.accept ⟨38, of_decide_eq_true rfl⟩)
                                        (.accept ⟨46, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨70, of_decide_eq_true rfl⟩)
                                        (.accept ⟨78, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨54, of_decide_eq_true rfl⟩)
                                        (.accept ⟨62, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨86, of_decide_eq_true rfl⟩)
                                        (.accept ⟨94, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))))
                                      (.reject ⟨616, of_decide_eq_true rfl⟩)))
                                  (.reject ⟨300, of_decide_eq_true rfl⟩)))
                              (.reject ⟨198, of_decide_eq_true rfl⟩)))
                          (.reject ⟨506, of_decide_eq_true rfl⟩))
                        (.reject ⟨523, of_decide_eq_true rfl⟩))))
                  (.reject ⟨741, of_decide_eq_true rfl⟩))
                (.reject ⟨536, of_decide_eq_true rfl⟩))
              (.reject ⟨357, of_decide_eq_true rfl⟩))
            (.reject ⟨348, of_decide_eq_true rfl⟩))
          (.reject ⟨115, of_decide_eq_true rfl⟩))
        (.split ⟨81, of_decide_eq_true rfl⟩
          (.reject ⟨494, of_decide_eq_true rfl⟩)
          (.split ⟨35, of_decide_eq_true rfl⟩
            (.reject ⟨420, of_decide_eq_true rfl⟩)
            (.split ⟨18, of_decide_eq_true rfl⟩
              (.split ⟨102, of_decide_eq_true rfl⟩
                (.split ⟨138, of_decide_eq_true rfl⟩
                  (.reject ⟨496, of_decide_eq_true rfl⟩)
                  (.split ⟨99, of_decide_eq_true rfl⟩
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
                                        (.accept ⟨124, of_decide_eq_true rfl⟩)
                                        (.accept ⟨131, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨145, of_decide_eq_true rfl⟩)
                                        (.accept ⟨152, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨197, of_decide_eq_true rfl⟩)
                                        (.accept ⟨204, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨219, of_decide_eq_true rfl⟩)
                                        (.accept ⟨226, of_decide_eq_true rfl⟩))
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
                                        (.accept ⟨125, of_decide_eq_true rfl⟩)
                                        (.accept ⟨132, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨146, of_decide_eq_true rfl⟩)
                                        (.accept ⟨153, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨198, of_decide_eq_true rfl⟩)
                                        (.accept ⟨205, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨220, of_decide_eq_true rfl⟩)
                                        (.accept ⟨227, of_decide_eq_true rfl⟩))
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
                                        (.accept ⟨138, of_decide_eq_true rfl⟩)
                                        (.accept ⟨211, of_decide_eq_true rfl⟩))
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨72, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨159, of_decide_eq_true rfl⟩)
                                        (.accept ⟨166, of_decide_eq_true rfl⟩))
                                        (.reject ⟨357, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨233, of_decide_eq_true rfl⟩)
                                        (.accept ⟨240, of_decide_eq_true rfl⟩))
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
                                        (.accept ⟨139, of_decide_eq_true rfl⟩)
                                        (.accept ⟨212, of_decide_eq_true rfl⟩))
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨72, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨160, of_decide_eq_true rfl⟩)
                                        (.accept ⟨167, of_decide_eq_true rfl⟩))
                                        (.reject ⟨357, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨234, of_decide_eq_true rfl⟩)
                                        (.accept ⟨241, of_decide_eq_true rfl⟩))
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
                      (.reject ⟨739, of_decide_eq_true rfl⟩))
                    (.reject ⟨538, of_decide_eq_true rfl⟩)))
                (.reject ⟨495, of_decide_eq_true rfl⟩))
              (.reject ⟨64, of_decide_eq_true rfl⟩)))))))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch29Checked : Certificate.checkMask projection candidates clauses
    535217895398558921676184221774017158520504320
    92842601197556737875043739037733683082561568
    certificateBranch29 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch27 : Certificate 149 1467 991 :=
  .split ⟨123, of_decide_eq_true rfl⟩ certificateBranch28
    certificateBranch29

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch27Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676277747712
    92842601197556737875043739037733683082561568
    certificateBranch27 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676277747712
    92842601197556737875043739037733683082561568
    535217895398558921676184221774017158520504320
    92842611831380704154370722268190165325318176
    ⟨123, of_decide_eq_true rfl⟩ certificateBranch28 certificateBranch29
    (by decide +kernel) certificateBranch28Checked certificateBranch29Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch30 : Certificate 149 1467 991 :=
  (.reject ⟨118, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch30Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676344856576
    92842601197556737875043739037733683015452704
    certificateBranch30 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert48 : Certificate 149 1467 991 :=
  .split ⟨26, of_decide_eq_true rfl⟩ certificateBranch27
    certificateBranch30

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert48Checked : Certificate.checkMask projection candidates clauses
    535217884764734955396857238543560676277747712
    92842601197556737875043739037733683015452704
    cert48 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764734955396857238543560676277747712
    92842601197556737875043739037733683015452704
    535217884764734955396857238543560676344856576
    92842601197556737875043739037733683082561568
    ⟨26, of_decide_eq_true rfl⟩ certificateBranch27 certificateBranch30
    (by decide +kernel) certificateBranch27Checked certificateBranch30Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch36 : Certificate 149 1467 991 :=
  (.reject ⟨553, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch36Checked : Certificate.checkMask projection candidates clauses
    535217884764816085035271845225256465282891776
    92842601197480758067499513360493901212813360
    certificateBranch36 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch38 : Certificate 149 1467 991 :=
  (.reject ⟨554, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch38Checked : Certificate.checkMask projection candidates clauses
    535217884764821155637672758142862452095713280
    92842601202667984323633428071418410729211952
    certificateBranch38 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch41 : Certificate 149 1467 991 :=
  (.split ⟨25, of_decide_eq_true rfl⟩
    (.split ⟨64, of_decide_eq_true rfl⟩
      (.split ⟨97, of_decide_eq_true rfl⟩
        (.split ⟨74, of_decide_eq_true rfl⟩
          (.split ⟨73, of_decide_eq_true rfl⟩
            (.split ⟨38, of_decide_eq_true rfl⟩
              (.split ⟨99, of_decide_eq_true rfl⟩
                (.split ⟨82, of_decide_eq_true rfl⟩
                  (.split ⟨119, of_decide_eq_true rfl⟩
                    (.split ⟨111, of_decide_eq_true rfl⟩
                      (.split ⟨117, of_decide_eq_true rfl⟩
                        (.split ⟨118, of_decide_eq_true rfl⟩
                          (.split ⟨98, of_decide_eq_true rfl⟩
                            (.split ⟨7, of_decide_eq_true rfl⟩
                              (.split ⟨87, of_decide_eq_true rfl⟩
                                (.split ⟨29, of_decide_eq_true rfl⟩
                                  (.split ⟨84, of_decide_eq_true rfl⟩
                                    (.split ⟨120, of_decide_eq_true rfl⟩
                                      (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨123, of_decide_eq_true rfl⟩
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨26, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨13, of_decide_eq_true rfl⟩
                                        (.split ⟨9, of_decide_eq_true rfl⟩
                                        (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨251, of_decide_eq_true rfl⟩)
                                        (.accept ⟨255, of_decide_eq_true rfl⟩))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨83, of_decide_eq_true rfl⟩))
                                        (.reject ⟨32, of_decide_eq_true rfl⟩))
                                        (.reject ⟨55, of_decide_eq_true rfl⟩))
                                        (.reject ⟨443, of_decide_eq_true rfl⟩))
                                        (.reject ⟨565, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨297, of_decide_eq_true rfl⟩)
                                        (.accept ⟨299, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨26, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨13, of_decide_eq_true rfl⟩
                                        (.split ⟨9, of_decide_eq_true rfl⟩
                                        (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨252, of_decide_eq_true rfl⟩)
                                        (.accept ⟨256, of_decide_eq_true rfl⟩))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨83, of_decide_eq_true rfl⟩))
                                        (.reject ⟨32, of_decide_eq_true rfl⟩))
                                        (.reject ⟨55, of_decide_eq_true rfl⟩))
                                        (.reject ⟨443, of_decide_eq_true rfl⟩))
                                        (.reject ⟨565, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨298, of_decide_eq_true rfl⟩)
                                        (.accept ⟨300, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨131, of_decide_eq_true rfl⟩))
                                        (.split ⟨26, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨13, of_decide_eq_true rfl⟩
                                        (.split ⟨9, of_decide_eq_true rfl⟩
                                        (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.reject ⟨660, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.reject ⟨661, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨253, of_decide_eq_true rfl⟩)
                                        (.accept ⟨257, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨254, of_decide_eq_true rfl⟩)
                                        (.accept ⟨258, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨83, of_decide_eq_true rfl⟩))
                                        (.reject ⟨32, of_decide_eq_true rfl⟩))
                                        (.reject ⟨55, of_decide_eq_true rfl⟩))
                                        (.reject ⟨443, of_decide_eq_true rfl⟩))
                                        (.reject ⟨565, of_decide_eq_true rfl⟩))
                                        (.reject ⟨657, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨655, of_decide_eq_true rfl⟩))
                                      (.reject ⟨642, of_decide_eq_true rfl⟩))
                                    (.reject ⟨439, of_decide_eq_true rfl⟩))
                                  (.reject ⟨153, of_decide_eq_true rfl⟩))
                                (.reject ⟨138, of_decide_eq_true rfl⟩))
                              (.reject ⟨28, of_decide_eq_true rfl⟩))
                            (.split ⟨123, of_decide_eq_true rfl⟩
                              (.split ⟨17, of_decide_eq_true rfl⟩
                                (.split ⟨87, of_decide_eq_true rfl⟩
                                  (.split ⟨84, of_decide_eq_true rfl⟩
                                    (.split ⟨40, of_decide_eq_true rfl⟩
                                      (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨26, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨13, of_decide_eq_true rfl⟩
                                        (.split ⟨9, of_decide_eq_true rfl⟩
                                        (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨259, of_decide_eq_true rfl⟩)
                                        (.accept ⟨263, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨271, of_decide_eq_true rfl⟩)
                                        (.accept ⟨275, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨83, of_decide_eq_true rfl⟩))
                                        (.reject ⟨32, of_decide_eq_true rfl⟩))
                                        (.reject ⟨55, of_decide_eq_true rfl⟩))
                                        (.reject ⟨443, of_decide_eq_true rfl⟩))
                                        (.reject ⟨565, of_decide_eq_true rfl⟩))
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨301, of_decide_eq_true rfl⟩)
                                        (.accept ⟨303, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨307, of_decide_eq_true rfl⟩)
                                        (.accept ⟨309, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                      (.split ⟨26, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨13, of_decide_eq_true rfl⟩
                                        (.split ⟨9, of_decide_eq_true rfl⟩
                                        (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨260, of_decide_eq_true rfl⟩)
                                        (.accept ⟨264, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨272, of_decide_eq_true rfl⟩)
                                        (.accept ⟨276, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨83, of_decide_eq_true rfl⟩))
                                        (.reject ⟨32, of_decide_eq_true rfl⟩))
                                        (.reject ⟨55, of_decide_eq_true rfl⟩))
                                        (.reject ⟨443, of_decide_eq_true rfl⟩))
                                        (.reject ⟨565, of_decide_eq_true rfl⟩))
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨302, of_decide_eq_true rfl⟩)
                                        (.accept ⟨304, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨308, of_decide_eq_true rfl⟩)
                                        (.accept ⟨310, of_decide_eq_true rfl⟩)))))
                                    (.reject ⟨439, of_decide_eq_true rfl⟩))
                                  (.split ⟨86, of_decide_eq_true rfl⟩
                                    (.reject ⟨455, of_decide_eq_true rfl⟩)
                                    (.split ⟨40, of_decide_eq_true rfl⟩
                                      (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨26, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨13, of_decide_eq_true rfl⟩
                                        (.split ⟨9, of_decide_eq_true rfl⟩
                                        (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨267, of_decide_eq_true rfl⟩)
                                        (.reject ⟨559, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨279, of_decide_eq_true rfl⟩)
                                        (.accept ⟨283, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨83, of_decide_eq_true rfl⟩))
                                        (.reject ⟨32, of_decide_eq_true rfl⟩))
                                        (.reject ⟨55, of_decide_eq_true rfl⟩))
                                        (.reject ⟨443, of_decide_eq_true rfl⟩))
                                        (.reject ⟨565, of_decide_eq_true rfl⟩))
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨305, of_decide_eq_true rfl⟩)
                                        (.reject ⟨559, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨311, of_decide_eq_true rfl⟩)
                                        (.accept ⟨313, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                      (.split ⟨26, of_decide_eq_true rfl⟩
                                        (.split ⟨143, of_decide_eq_true rfl⟩
                                        (.split ⟨85, of_decide_eq_true rfl⟩
                                        (.split ⟨13, of_decide_eq_true rfl⟩
                                        (.split ⟨9, of_decide_eq_true rfl⟩
                                        (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨268, of_decide_eq_true rfl⟩)
                                        (.reject ⟨559, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨280, of_decide_eq_true rfl⟩)
                                        (.accept ⟨284, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨83, of_decide_eq_true rfl⟩))
                                        (.reject ⟨32, of_decide_eq_true rfl⟩))
                                        (.reject ⟨55, of_decide_eq_true rfl⟩))
                                        (.reject ⟨443, of_decide_eq_true rfl⟩))
                                        (.reject ⟨565, of_decide_eq_true rfl⟩))
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨306, of_decide_eq_true rfl⟩)
                                        (.reject ⟨559, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨312, of_decide_eq_true rfl⟩)
                                        (.accept ⟨314, of_decide_eq_true rfl⟩)))))))
                                (.reject ⟨131, of_decide_eq_true rfl⟩))
                              (.split ⟨26, of_decide_eq_true rfl⟩
                                (.split ⟨143, of_decide_eq_true rfl⟩
                                  (.split ⟨85, of_decide_eq_true rfl⟩
                                    (.split ⟨13, of_decide_eq_true rfl⟩
                                      (.split ⟨9, of_decide_eq_true rfl⟩
                                        (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.split ⟨88, of_decide_eq_true rfl⟩
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.reject ⟨660, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.reject ⟨661, of_decide_eq_true rfl⟩)
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨261, of_decide_eq_true rfl⟩)
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨265, of_decide_eq_true rfl⟩)
                                        (.accept ⟨269, of_decide_eq_true rfl⟩)))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨273, of_decide_eq_true rfl⟩)
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨277, of_decide_eq_true rfl⟩)
                                        (.accept ⟨281, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨262, of_decide_eq_true rfl⟩)
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨266, of_decide_eq_true rfl⟩)
                                        (.accept ⟨270, of_decide_eq_true rfl⟩)))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨274, of_decide_eq_true rfl⟩)
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨278, of_decide_eq_true rfl⟩)
                                        (.accept ⟨282, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩))))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.reject ⟨439, of_decide_eq_true rfl⟩)
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.reject ⟨559, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨285, of_decide_eq_true rfl⟩)
                                        (.accept ⟨286, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨440, of_decide_eq_true rfl⟩))))))
                                        (.reject ⟨456, of_decide_eq_true rfl⟩))
                                        (.reject ⟨83, of_decide_eq_true rfl⟩))
                                        (.reject ⟨32, of_decide_eq_true rfl⟩))
                                      (.reject ⟨55, of_decide_eq_true rfl⟩))
                                    (.reject ⟨443, of_decide_eq_true rfl⟩))
                                  (.reject ⟨565, of_decide_eq_true rfl⟩))
                                (.reject ⟨657, of_decide_eq_true rfl⟩))))
                          (.reject ⟨635, of_decide_eq_true rfl⟩))
                        (.reject ⟨622, of_decide_eq_true rfl⟩))
                      (.reject ⟨594, of_decide_eq_true rfl⟩))
                    (.reject ⟨561, of_decide_eq_true rfl⟩))
                  (.reject ⟨555, of_decide_eq_true rfl⟩))
                (.reject ⟨536, of_decide_eq_true rfl⟩))
              (.reject ⟨175, of_decide_eq_true rfl⟩))
            (.reject ⟨363, of_decide_eq_true rfl⟩))
          (.reject ⟨366, of_decide_eq_true rfl⟩))
        (.reject ⟨526, of_decide_eq_true rfl⟩))
      (.reject ⟨348, of_decide_eq_true rfl⟩))
    (.reject ⟨115, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch41Checked : Certificate.checkMask projection candidates clauses
    535217884770013452496207585771392948424933376
    93191050341202733403445253182419144645019696
    certificateBranch41 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch42 : Certificate 149 1467 991 :=
  (.split ⟨26, of_decide_eq_true rfl⟩
    (.reject ⟨495, of_decide_eq_true rfl⟩)
    (.split ⟨38, of_decide_eq_true rfl⟩
      (.split ⟨123, of_decide_eq_true rfl⟩
        (.split ⟨17, of_decide_eq_true rfl⟩
          (.split ⟨97, of_decide_eq_true rfl⟩
            (.split ⟨74, of_decide_eq_true rfl⟩
              (.split ⟨73, of_decide_eq_true rfl⟩
                (.split ⟨82, of_decide_eq_true rfl⟩
                  (.split ⟨111, of_decide_eq_true rfl⟩
                    (.split ⟨117, of_decide_eq_true rfl⟩
                      (.split ⟨118, of_decide_eq_true rfl⟩
                        (.split ⟨98, of_decide_eq_true rfl⟩
                          (.split ⟨7, of_decide_eq_true rfl⟩
                            (.split ⟨87, of_decide_eq_true rfl⟩
                              (.split ⟨29, of_decide_eq_true rfl⟩
                                (.split ⟨84, of_decide_eq_true rfl⟩
                                  (.split ⟨120, of_decide_eq_true rfl⟩
                                    (.split ⟨122, of_decide_eq_true rfl⟩
                                      (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨119, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨335, of_decide_eq_true rfl⟩)
                                        (.accept ⟨339, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨391, of_decide_eq_true rfl⟩)
                                        (.accept ⟨395, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨347, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨490, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨336, of_decide_eq_true rfl⟩)
                                        (.accept ⟨340, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨392, of_decide_eq_true rfl⟩)
                                        (.accept ⟨396, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨558, of_decide_eq_true rfl⟩))
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨536, of_decide_eq_true rfl⟩)
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨537, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨446, of_decide_eq_true rfl⟩)
                                        (.accept ⟨449, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))
                                      (.reject ⟨655, of_decide_eq_true rfl⟩))
                                    (.reject ⟨642, of_decide_eq_true rfl⟩))
                                  (.reject ⟨439, of_decide_eq_true rfl⟩))
                                (.reject ⟨153, of_decide_eq_true rfl⟩))
                              (.reject ⟨138, of_decide_eq_true rfl⟩))
                            (.reject ⟨28, of_decide_eq_true rfl⟩))
                          (.split ⟨99, of_decide_eq_true rfl⟩
                            (.split ⟨119, of_decide_eq_true rfl⟩
                              (.split ⟨84, of_decide_eq_true rfl⟩
                                (.split ⟨40, of_decide_eq_true rfl⟩
                                  (.split ⟨41, of_decide_eq_true rfl⟩
                                    (.split ⟨39, of_decide_eq_true rfl⟩
                                      (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.accept ⟨343, of_decide_eq_true rfl⟩)
                                        (.accept ⟨355, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨347, of_decide_eq_true rfl⟩)
                                        (.accept ⟨351, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨359, of_decide_eq_true rfl⟩)
                                        (.accept ⟨363, of_decide_eq_true rfl⟩))))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.accept ⟨399, of_decide_eq_true rfl⟩)
                                        (.accept ⟨411, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨403, of_decide_eq_true rfl⟩)
                                        (.accept ⟨407, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨415, of_decide_eq_true rfl⟩)
                                        (.accept ⟨419, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨347, of_decide_eq_true rfl⟩))
                                      (.reject ⟨192, of_decide_eq_true rfl⟩))
                                    (.reject ⟨199, of_decide_eq_true rfl⟩))
                                  (.split ⟨41, of_decide_eq_true rfl⟩
                                    (.reject ⟨490, of_decide_eq_true rfl⟩)
                                    (.split ⟨25, of_decide_eq_true rfl⟩
                                      (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.accept ⟨344, of_decide_eq_true rfl⟩)
                                        (.accept ⟨356, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨348, of_decide_eq_true rfl⟩)
                                        (.accept ⟨352, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨360, of_decide_eq_true rfl⟩)
                                        (.accept ⟨364, of_decide_eq_true rfl⟩))))
                                      (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.accept ⟨400, of_decide_eq_true rfl⟩)
                                        (.accept ⟨412, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨404, of_decide_eq_true rfl⟩)
                                        (.accept ⟨408, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨416, of_decide_eq_true rfl⟩)
                                        (.accept ⟨420, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                                (.split ⟨87, of_decide_eq_true rfl⟩
                                  (.reject ⟨439, of_decide_eq_true rfl⟩)
                                  (.split ⟨86, of_decide_eq_true rfl⟩
                                    (.reject ⟨455, of_decide_eq_true rfl⟩)
                                    (.split ⟨7, of_decide_eq_true rfl⟩
                                      (.reject ⟨489, of_decide_eq_true rfl⟩)
                                      (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨367, of_decide_eq_true rfl⟩)
                                        (.accept ⟨423, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨347, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨490, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨368, of_decide_eq_true rfl⟩)
                                        (.accept ⟨424, of_decide_eq_true rfl⟩))))))))
                              (.reject ⟨558, of_decide_eq_true rfl⟩))
                            (.split ⟨25, of_decide_eq_true rfl⟩
                              (.reject ⟨536, of_decide_eq_true rfl⟩)
                              (.split ⟨28, of_decide_eq_true rfl⟩
                                (.split ⟨41, of_decide_eq_true rfl⟩
                                  (.reject ⟨537, of_decide_eq_true rfl⟩)
                                  (.split ⟨40, of_decide_eq_true rfl⟩
                                    (.reject ⟨199, of_decide_eq_true rfl⟩)
                                    (.split ⟨84, of_decide_eq_true rfl⟩
                                      (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.accept ⟨452, of_decide_eq_true rfl⟩)
                                        (.accept ⟨464, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨455, of_decide_eq_true rfl⟩)
                                        (.accept ⟨458, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨467, of_decide_eq_true rfl⟩)
                                        (.accept ⟨470, of_decide_eq_true rfl⟩))))
                                      (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.reject ⟨439, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.reject ⟨489, of_decide_eq_true rfl⟩)
                                        (.accept ⟨473, of_decide_eq_true rfl⟩)))))))
                                (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                      (.reject ⟨622, of_decide_eq_true rfl⟩))
                    (.reject ⟨594, of_decide_eq_true rfl⟩))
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
                    (.split ⟨94, of_decide_eq_true rfl⟩
                      (.split ⟨89, of_decide_eq_true rfl⟩
                        (.reject ⟨525, of_decide_eq_true rfl⟩)
                        (.split ⟨100, of_decide_eq_true rfl⟩
                          (.split ⟨115, of_decide_eq_true rfl⟩
                            (.split ⟨98, of_decide_eq_true rfl⟩
                              (.split ⟨7, of_decide_eq_true rfl⟩
                                (.split ⟨87, of_decide_eq_true rfl⟩
                                  (.split ⟨29, of_decide_eq_true rfl⟩
                                    (.split ⟨84, of_decide_eq_true rfl⟩
                                      (.split ⟨120, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨119, of_decide_eq_true rfl⟩
                                        (.split ⟨111, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨337, of_decide_eq_true rfl⟩)
                                        (.accept ⟨341, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨393, of_decide_eq_true rfl⟩)
                                        (.accept ⟨397, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨594, of_decide_eq_true rfl⟩))
                                        (.reject ⟨558, of_decide_eq_true rfl⟩))
                                        (.reject ⟨552, of_decide_eq_true rfl⟩))
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨536, of_decide_eq_true rfl⟩)
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨447, of_decide_eq_true rfl⟩)
                                        (.accept ⟨450, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨655, of_decide_eq_true rfl⟩))
                                        (.reject ⟨642, of_decide_eq_true rfl⟩))
                                      (.reject ⟨439, of_decide_eq_true rfl⟩))
                                    (.reject ⟨153, of_decide_eq_true rfl⟩))
                                  (.reject ⟨138, of_decide_eq_true rfl⟩))
                                (.reject ⟨28, of_decide_eq_true rfl⟩))
                              (.split ⟨99, of_decide_eq_true rfl⟩
                                (.split ⟨73, of_decide_eq_true rfl⟩
                                  (.split ⟨119, of_decide_eq_true rfl⟩
                                    (.split ⟨111, of_decide_eq_true rfl⟩
                                      (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.accept ⟨345, of_decide_eq_true rfl⟩)
                                        (.accept ⟨357, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨349, of_decide_eq_true rfl⟩)
                                        (.accept ⟨353, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨361, of_decide_eq_true rfl⟩)
                                        (.accept ⟨365, of_decide_eq_true rfl⟩))))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.accept ⟨401, of_decide_eq_true rfl⟩)
                                        (.accept ⟨413, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨405, of_decide_eq_true rfl⟩)
                                        (.accept ⟨409, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨417, of_decide_eq_true rfl⟩)
                                        (.accept ⟨421, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.reject ⟨439, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.reject ⟨489, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨369, of_decide_eq_true rfl⟩)
                                        (.accept ⟨425, of_decide_eq_true rfl⟩))))))
                                      (.reject ⟨594, of_decide_eq_true rfl⟩))
                                    (.reject ⟨558, of_decide_eq_true rfl⟩))
                                  (.reject ⟨552, of_decide_eq_true rfl⟩))
                                (.split ⟨25, of_decide_eq_true rfl⟩
                                  (.reject ⟨536, of_decide_eq_true rfl⟩)
                                  (.split ⟨28, of_decide_eq_true rfl⟩
                                    (.split ⟨84, of_decide_eq_true rfl⟩
                                      (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.accept ⟨453, of_decide_eq_true rfl⟩)
                                        (.accept ⟨465, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨456, of_decide_eq_true rfl⟩)
                                        (.accept ⟨459, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨468, of_decide_eq_true rfl⟩)
                                        (.accept ⟨471, of_decide_eq_true rfl⟩))))
                                      (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.reject ⟨439, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.reject ⟨489, of_decide_eq_true rfl⟩)
                                        (.accept ⟨474, of_decide_eq_true rfl⟩)))))
                                    (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                            (.reject ⟨616, of_decide_eq_true rfl⟩))
                          (.reject ⟨541, of_decide_eq_true rfl⟩)))
                      (.reject ⟨506, of_decide_eq_true rfl⟩))))
                (.reject ⟨191, of_decide_eq_true rfl⟩))))
          (.reject ⟨131, of_decide_eq_true rfl⟩))
        (.reject ⟨496, of_decide_eq_true rfl⟩))
      (.reject ⟨169, of_decide_eq_true rfl⟩)))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch42Checked : Certificate.checkMask projection candidates clauses
    535217884770013457447967742912914048021430272
    93191050341202728451685096040898045048522800
    certificateBranch42 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch40 : Certificate 149 1467 991 :=
  .split ⟨92, of_decide_eq_true rfl⟩ certificateBranch41
    certificateBranch42

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch40Checked : Certificate.checkMask projection candidates clauses
    535217884770013452496207585771392948424933376
    93191050341202728451685096040898045048522800
    certificateBranch40 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884770013452496207585771392948424933376
    93191050341202728451685096040898045048522800
    535217884770013457447967742912914048021430272
    93191050341202733403445253182419144645019696
    ⟨92, of_decide_eq_true rfl⟩ certificateBranch41 certificateBranch42
    (by decide +kernel) certificateBranch41Checked certificateBranch42Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch43 : Certificate 149 1467 991 :=
  (.reject ⟨746, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch43Checked : Certificate.checkMask projection candidates clauses
    535566333913740493482794081369403079073464320
    92842601197475687465098600442887914399991856
    certificateBranch43 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch39 : Certificate 149 1467 991 :=
  .split ⟨138, of_decide_eq_true rfl⟩ certificateBranch40
    certificateBranch43

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch39Checked : Certificate.checkMask projection candidates clauses
    535217884770013452496207585771392948424933376
    92842601197475687465098600442887914399991856
    certificateBranch39 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884770013452496207585771392948424933376
    92842601197475687465098600442887914399991856
    535566333913740493482794081369403079073464320
    93191050341202728451685096040898045048522800
    ⟨138, of_decide_eq_true rfl⟩ certificateBranch40 certificateBranch43
    (by decide +kernel) certificateBranch40Checked certificateBranch43Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch37 : Certificate 149 1467 991 :=
  .split ⟨112, of_decide_eq_true rfl⟩ certificateBranch38
    certificateBranch39

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch37Checked : Certificate.checkMask projection candidates clauses
    535217884764821155637672758142862452095713280
    92842601197475687465098600442887914399991856
    certificateBranch37 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535217884764821155637672758142862452095713280
    92842601197475687465098600442887914399991856
    535217884770013452496207585771392948424933376
    92842601202667984323633428071418410729211952
    ⟨112, of_decide_eq_true rfl⟩ certificateBranch38 certificateBranch39
    (by decide +kernel) certificateBranch38Checked certificateBranch39Checked

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
