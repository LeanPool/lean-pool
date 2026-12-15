/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateTable.Coverage11

/-! # Coverage certificate for the topology profiles -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch231 : Certificate 149 1467 991 :=
  (.reject ⟨196, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch231Checked : Certificate.checkMask projection candidates clauses
    546368257862543322068016997840311841309327360
    3639620403353113194001127417008630853272608
    certificateBranch231 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch233 : Certificate 149 1467 991 :=
  (.reject ⟨34, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch233Checked : Certificate.checkMask projection candidates clauses
    546368257862543322068016997840311841309328384
    3639620404651187408634834324141254935576608
    certificateBranch233 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch235 : Certificate 149 1467 991 :=
  (.reject ⟨526, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch235Checked : Certificate.checkMask projection candidates clauses
    546368257863841396282650704747444465391633408
    3639620403353118145761284558529730449768480
    certificateBranch235 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch237 : Certificate 149 1467 991 :=
  (.reject ⟨493, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch237Checked : Certificate.checkMask projection candidates clauses
    546368257863841401234410861888965564988130304
    3639620403353113194001145863752704562823200
    certificateBranch237 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch239 : Certificate 149 1467 991 :=
  (.reject ⟨553, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch239Checked : Certificate.checkMask projection candidates clauses
    546368257863841401234410880335709638697681920
    3639620403358183796402040334614617666093088
    certificateBranch239 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch240 : Certificate 149 1467 991 :=
  (.split ⟨26, of_decide_eq_true rfl⟩
    (.reject ⟨495, of_decide_eq_true rfl⟩)
    (.split ⟨112, of_decide_eq_true rfl⟩
      (.reject ⟨554, of_decide_eq_true rfl⟩)
      (.split ⟨85, of_decide_eq_true rfl⟩
        (.reject ⟨566, of_decide_eq_true rfl⟩)
        (.split ⟨30, of_decide_eq_true rfl⟩
          (.reject ⟨442, of_decide_eq_true rfl⟩)
          (.split ⟨98, of_decide_eq_true rfl⟩
            (.split ⟨7, of_decide_eq_true rfl⟩
              (.split ⟨87, of_decide_eq_true rfl⟩
                (.split ⟨4, of_decide_eq_true rfl⟩
                  (.split ⟨29, of_decide_eq_true rfl⟩
                    (.split ⟨56, of_decide_eq_true rfl⟩
                      (.split ⟨6, of_decide_eq_true rfl⟩
                        (.split ⟨11, of_decide_eq_true rfl⟩
                          (.split ⟨69, of_decide_eq_true rfl⟩
                            (.split ⟨72, of_decide_eq_true rfl⟩
                              (.split ⟨79, of_decide_eq_true rfl⟩
                                (.split ⟨146, of_decide_eq_true rfl⟩
                                  (.split ⟨38, of_decide_eq_true rfl⟩
                                    (.split ⟨50, of_decide_eq_true rfl⟩
                                      (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨96, of_decide_eq_true rfl⟩
                                        (.split ⟨120, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨123, of_decide_eq_true rfl⟩
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨138, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨119, of_decide_eq_true rfl⟩
                                        (.split ⟨111, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨338, of_decide_eq_true rfl⟩)
                                        (.accept ⟨342, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨394, of_decide_eq_true rfl⟩)
                                        (.accept ⟨398, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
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
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨448, of_decide_eq_true rfl⟩)
                                        (.accept ⟨451, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨117, of_decide_eq_true rfl⟩)))))))))
                                        (.reject ⟨742, of_decide_eq_true rfl⟩))
                                        (.reject ⟨131, of_decide_eq_true rfl⟩))
                                        (.reject ⟨657, of_decide_eq_true rfl⟩))
                                        (.reject ⟨655, of_decide_eq_true rfl⟩))
                                        (.reject ⟨642, of_decide_eq_true rfl⟩))
                                        (.reject ⟨518, of_decide_eq_true rfl⟩))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨383, of_decide_eq_true rfl⟩))
                                      (.reject ⟨302, of_decide_eq_true rfl⟩))
                                    (.reject ⟨169, of_decide_eq_true rfl⟩))
                                  (.reject ⟨146, of_decide_eq_true rfl⟩))
                                (.reject ⟨396, of_decide_eq_true rfl⟩))
                              (.reject ⟨359, of_decide_eq_true rfl⟩))
                            (.reject ⟨266, of_decide_eq_true rfl⟩))
                          (.reject ⟨43, of_decide_eq_true rfl⟩))
                        (.reject ⟨23, of_decide_eq_true rfl⟩))
                      (.reject ⟨315, of_decide_eq_true rfl⟩))
                    (.reject ⟨153, of_decide_eq_true rfl⟩))
                  (.reject ⟨12, of_decide_eq_true rfl⟩))
                (.reject ⟨138, of_decide_eq_true rfl⟩))
              (.reject ⟨28, of_decide_eq_true rfl⟩))
            (.split ⟨11, of_decide_eq_true rfl⟩
              (.split ⟨69, of_decide_eq_true rfl⟩
                (.split ⟨146, of_decide_eq_true rfl⟩
                  (.split ⟨38, of_decide_eq_true rfl⟩
                    (.split ⟨6, of_decide_eq_true rfl⟩
                      (.split ⟨50, of_decide_eq_true rfl⟩
                        (.split ⟨56, of_decide_eq_true rfl⟩
                          (.split ⟨78, of_decide_eq_true rfl⟩
                            (.split ⟨72, of_decide_eq_true rfl⟩
                              (.split ⟨79, of_decide_eq_true rfl⟩
                                (.split ⟨96, of_decide_eq_true rfl⟩
                                  (.split ⟨4, of_decide_eq_true rfl⟩
                                    (.split ⟨123, of_decide_eq_true rfl⟩
                                      (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨138, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨119, of_decide_eq_true rfl⟩
                                        (.split ⟨111, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.accept ⟨346, of_decide_eq_true rfl⟩)
                                        (.accept ⟨358, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨350, of_decide_eq_true rfl⟩)
                                        (.accept ⟨354, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨362, of_decide_eq_true rfl⟩)
                                        (.accept ⟨366, of_decide_eq_true rfl⟩))))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.accept ⟨402, of_decide_eq_true rfl⟩)
                                        (.accept ⟨414, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨406, of_decide_eq_true rfl⟩)
                                        (.accept ⟨410, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨418, of_decide_eq_true rfl⟩)
                                        (.accept ⟨422, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.reject ⟨439, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.reject ⟨489, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨370, of_decide_eq_true rfl⟩)
                                        (.accept ⟨426, of_decide_eq_true rfl⟩))))))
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
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.accept ⟨454, of_decide_eq_true rfl⟩)
                                        (.accept ⟨466, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨457, of_decide_eq_true rfl⟩)
                                        (.accept ⟨460, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨469, of_decide_eq_true rfl⟩)
                                        (.accept ⟨472, of_decide_eq_true rfl⟩))))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.reject ⟨439, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.reject ⟨489, of_decide_eq_true rfl⟩)
                                        (.accept ⟨475, of_decide_eq_true rfl⟩))))))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨117, of_decide_eq_true rfl⟩)))))))))
                                        (.reject ⟨743, of_decide_eq_true rfl⟩))
                                        (.reject ⟨131, of_decide_eq_true rfl⟩))
                                      (.reject ⟨657, of_decide_eq_true rfl⟩))
                                    (.reject ⟨13, of_decide_eq_true rfl⟩))
                                  (.reject ⟨518, of_decide_eq_true rfl⟩))
                                (.reject ⟨395, of_decide_eq_true rfl⟩))
                              (.reject ⟨358, of_decide_eq_true rfl⟩))
                            (.reject ⟨383, of_decide_eq_true rfl⟩))
                          (.reject ⟨318, of_decide_eq_true rfl⟩))
                        (.reject ⟨302, of_decide_eq_true rfl⟩))
                      (.reject ⟨24, of_decide_eq_true rfl⟩))
                    (.reject ⟨169, of_decide_eq_true rfl⟩))
                  (.split ⟨79, of_decide_eq_true rfl⟩
                    (.reject ⟨146, of_decide_eq_true rfl⟩)
                    (.split ⟨78, of_decide_eq_true rfl⟩
                      (.reject ⟨395, of_decide_eq_true rfl⟩)
                      (.split ⟨32, of_decide_eq_true rfl⟩
                        (.reject ⟨382, of_decide_eq_true rfl⟩)
                        (.split ⟨50, of_decide_eq_true rfl⟩
                          (.reject ⟨383, of_decide_eq_true rfl⟩)
                          (.split ⟨51, of_decide_eq_true rfl⟩
                            (.reject ⟨301, of_decide_eq_true rfl⟩)
                            (.split ⟨123, of_decide_eq_true rfl⟩
                              (.reject ⟨384, of_decide_eq_true rfl⟩)
                              (.split ⟨87, of_decide_eq_true rfl⟩
                                (.reject ⟨396, of_decide_eq_true rfl⟩)
                                (.split ⟨91, of_decide_eq_true rfl⟩
                                  (.reject ⟨397, of_decide_eq_true rfl⟩)
                                  (.split ⟨111, of_decide_eq_true rfl⟩
                                    (.reject ⟨399, of_decide_eq_true rfl⟩)
                                    (.split ⟨115, of_decide_eq_true rfl⟩
                                      (.reject ⟨400, of_decide_eq_true rfl⟩)
                                      (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.reject ⟨401, of_decide_eq_true rfl⟩)
                                        (.split ⟨124, of_decide_eq_true rfl⟩
                                        (.reject ⟨402, of_decide_eq_true rfl⟩)
                                        (.split ⟨138, of_decide_eq_true rfl⟩
                                        (.reject ⟨403, of_decide_eq_true rfl⟩)
                                        (.split ⟨3, of_decide_eq_true rfl⟩
                                        (.reject ⟨406, of_decide_eq_true rfl⟩)
                                        (.split ⟨76, of_decide_eq_true rfl⟩
                                        (.split ⟨66, of_decide_eq_true rfl⟩
                                        (.reject ⟨6, of_decide_eq_true rfl⟩)
                                        (.split ⟨61, of_decide_eq_true rfl⟩
                                        (.split ⟨12, of_decide_eq_true rfl⟩
                                        (.reject ⟨8, of_decide_eq_true rfl⟩)
                                        (.split ⟨77, of_decide_eq_true rfl⟩
                                        (.reject ⟨51, of_decide_eq_true rfl⟩)
                                        (.split ⟨70, of_decide_eq_true rfl⟩
                                        (.split ⟨59, of_decide_eq_true rfl⟩
                                        (.reject ⟨375, of_decide_eq_true rfl⟩)
                                        (.split ⟨95, of_decide_eq_true rfl⟩
                                        (.reject ⟨376, of_decide_eq_true rfl⟩)
                                        (.split ⟨67, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.reject ⟨408, of_decide_eq_true rfl⟩)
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
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.reject ⟨363, of_decide_eq_true rfl⟩)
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
                                        (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.reject ⟨33, of_decide_eq_true rfl⟩)
                                        (.split ⟨19, of_decide_eq_true rfl⟩
                                        (.reject ⟨475, of_decide_eq_true rfl⟩)
                                        (.split ⟨0, of_decide_eq_true rfl⟩
                                        (.reject ⟨531, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨536, of_decide_eq_true rfl⟩)
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨72, of_decide_eq_true rfl⟩
                                        (.reject ⟨381, of_decide_eq_true rfl⟩)
                                        (.split ⟨75, of_decide_eq_true rfl⟩
                                        (.reject ⟨595, of_decide_eq_true rfl⟩)
                                        (.split ⟨37, of_decide_eq_true rfl⟩
                                        (.reject ⟨368, of_decide_eq_true rfl⟩)
                                        (.split ⟨113, of_decide_eq_true rfl⟩
                                        (.reject ⟨369, of_decide_eq_true rfl⟩)
                                        (.split ⟨119, of_decide_eq_true rfl⟩
                                        (.reject ⟨598, of_decide_eq_true rfl⟩)
                                        (.split ⟨144, of_decide_eq_true rfl⟩
                                        (.reject ⟨599, of_decide_eq_true rfl⟩)
                                        (.split ⟨33, of_decide_eq_true rfl⟩
                                        (.split ⟨34, of_decide_eq_true rfl⟩
                                        (.reject ⟨760, of_decide_eq_true rfl⟩)
                                        (.split ⟨142, of_decide_eq_true rfl⟩
                                        (.reject ⟨170, of_decide_eq_true rfl⟩)
                                        (.split ⟨44, of_decide_eq_true rfl⟩
                                        (.reject ⟨761, of_decide_eq_true rfl⟩)
                                        (.split ⟨53, of_decide_eq_true rfl⟩
                                        (.reject ⟨236, of_decide_eq_true rfl⟩)
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨461, of_decide_eq_true rfl⟩)
                                        (.reject ⟨405, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨56, of_decide_eq_true rfl⟩
                                        (.split ⟨55, of_decide_eq_true rfl⟩
                                        (.split ⟨36, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.reject ⟨392, of_decide_eq_true rfl⟩)
                                        (.accept ⟨476, of_decide_eq_true rfl⟩))
                                        (.reject ⟨371, of_decide_eq_true rfl⟩))
                                        (.reject ⟨310, of_decide_eq_true rfl⟩))
                                        (.reject ⟨318, of_decide_eq_true rfl⟩))
                                        (.reject ⟨24, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))))))
                                        (.reject ⟨604, of_decide_eq_true rfl⟩))))))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))))))))))))))))
                                        (.reject ⟨407, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨374, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨7, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨5, of_decide_eq_true rfl⟩)))))))))))))))))
                (.reject ⟨266, of_decide_eq_true rfl⟩))
              (.split ⟨7, of_decide_eq_true rfl⟩
                (.split ⟨84, of_decide_eq_true rfl⟩
                  (.split ⟨25, of_decide_eq_true rfl⟩
                    (.reject ⟨42, of_decide_eq_true rfl⟩)
                    (.split ⟨56, of_decide_eq_true rfl⟩
                      (.reject ⟨43, of_decide_eq_true rfl⟩)
                      (.split ⟨123, of_decide_eq_true rfl⟩
                        (.reject ⟨44, of_decide_eq_true rfl⟩)
                        (.split ⟨28, of_decide_eq_true rfl⟩
                          (.split ⟨4, of_decide_eq_true rfl⟩
                            (.reject ⟨315, of_decide_eq_true rfl⟩)
                            (.split ⟨9, of_decide_eq_true rfl⟩
                              (.reject ⟨9, of_decide_eq_true rfl⟩)
                              (.split ⟨60, of_decide_eq_true rfl⟩
                                (.reject ⟨10, of_decide_eq_true rfl⟩)
                                (.split ⟨87, of_decide_eq_true rfl⟩
                                  (.reject ⟨12, of_decide_eq_true rfl⟩)
                                  (.split ⟨96, of_decide_eq_true rfl⟩
                                    (.reject ⟨13, of_decide_eq_true rfl⟩)
                                    (.split ⟨13, of_decide_eq_true rfl⟩
                                      (.reject ⟨32, of_decide_eq_true rfl⟩)
                                      (.split ⟨20, of_decide_eq_true rfl⟩
                                        (.reject ⟨33, of_decide_eq_true rfl⟩)
                                        (.split ⟨21, of_decide_eq_true rfl⟩
                                        (.reject ⟨316, of_decide_eq_true rfl⟩)
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.reject ⟨318, of_decide_eq_true rfl⟩)
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.reject ⟨66, of_decide_eq_true rfl⟩)
                                        (.split ⟨111, of_decide_eq_true rfl⟩
                                        (.reject ⟨166, of_decide_eq_true rfl⟩)
                                        (.split ⟨146, of_decide_eq_true rfl⟩
                                        (.reject ⟨169, of_decide_eq_true rfl⟩)
                                        (.split ⟨79, of_decide_eq_true rfl⟩
                                        (.reject ⟨146, of_decide_eq_true rfl⟩)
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
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.reject ⟨117, of_decide_eq_true rfl⟩)
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.reject ⟨300, of_decide_eq_true rfl⟩)
                                        (.split ⟨37, of_decide_eq_true rfl⟩
                                        (.reject ⟨368, of_decide_eq_true rfl⟩)
                                        (.split ⟨72, of_decide_eq_true rfl⟩
                                        (.reject ⟨381, of_decide_eq_true rfl⟩)
                                        (.split ⟨138, of_decide_eq_true rfl⟩
                                        (.reject ⟨360, of_decide_eq_true rfl⟩)
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.reject ⟨401, of_decide_eq_true rfl⟩)
                                        (.split ⟨124, of_decide_eq_true rfl⟩
                                        (.reject ⟨402, of_decide_eq_true rfl⟩)
                                        (.split ⟨3, of_decide_eq_true rfl⟩
                                        (.reject ⟨406, of_decide_eq_true rfl⟩)
                                        (.split ⟨76, of_decide_eq_true rfl⟩
                                        (.split ⟨66, of_decide_eq_true rfl⟩
                                        (.reject ⟨6, of_decide_eq_true rfl⟩)
                                        (.split ⟨61, of_decide_eq_true rfl⟩
                                        (.split ⟨12, of_decide_eq_true rfl⟩
                                        (.reject ⟨8, of_decide_eq_true rfl⟩)
                                        (.split ⟨77, of_decide_eq_true rfl⟩
                                        (.reject ⟨51, of_decide_eq_true rfl⟩)
                                        (.split ⟨70, of_decide_eq_true rfl⟩
                                        (.split ⟨95, of_decide_eq_true rfl⟩
                                        (.reject ⟨376, of_decide_eq_true rfl⟩)
                                        (.split ⟨67, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.reject ⟨408, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨19, of_decide_eq_true rfl⟩
                                        (.reject ⟨475, of_decide_eq_true rfl⟩)
                                        (.split ⟨0, of_decide_eq_true rfl⟩
                                        (.reject ⟨531, of_decide_eq_true rfl⟩)
                                        (.split ⟨119, of_decide_eq_true rfl⟩
                                        (.reject ⟨598, of_decide_eq_true rfl⟩)
                                        (.split ⟨144, of_decide_eq_true rfl⟩
                                        (.reject ⟨599, of_decide_eq_true rfl⟩)
                                        (.split ⟨34, of_decide_eq_true rfl⟩
                                        (.reject ⟨760, of_decide_eq_true rfl⟩)
                                        (.split ⟨142, of_decide_eq_true rfl⟩
                                        (.reject ⟨170, of_decide_eq_true rfl⟩)
                                        (.split ⟨44, of_decide_eq_true rfl⟩
                                        (.reject ⟨761, of_decide_eq_true rfl⟩)
                                        (.split ⟨53, of_decide_eq_true rfl⟩
                                        (.reject ⟨236, of_decide_eq_true rfl⟩)
                                        (.split ⟨69, of_decide_eq_true rfl⟩
                                        (.accept ⟨462, of_decide_eq_true rfl⟩)
                                        (.accept ⟨463, of_decide_eq_true rfl⟩))))))))))))
                                        (.reject ⟨407, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨374, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨7, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨5, of_decide_eq_true rfl⟩)))))))))))))))
                                        (.reject ⟨324, of_decide_eq_true rfl⟩)))))))))
                                        (.reject ⟨182, of_decide_eq_true rfl⟩))))))))
                                        (.reject ⟨60, of_decide_eq_true rfl⟩))))))))))))))))
                          (.reject ⟨148, of_decide_eq_true rfl⟩)))))
                  (.reject ⟨38, of_decide_eq_true rfl⟩))
                (.reject ⟨36, of_decide_eq_true rfl⟩))))))))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch240Checked : Certificate.checkMask projection candidates clauses
    546368257863846471836811793253315625510503424
    3639620403353113194001127417008630853271584
    certificateBranch240 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch238 : Certificate 149 1467 991 :=
  .split ⟨102, of_decide_eq_true rfl⟩ certificateBranch239
    certificateBranch240

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch238Checked : Certificate.checkMask projection candidates clauses
    546368257863841401234410880335709638697681920
    3639620403353113194001127417008630853271584
    certificateBranch238 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257863841401234410880335709638697681920
    3639620403353113194001127417008630853271584
    546368257863846471836811793253315625510503424
    3639620403358183796402040334614617666093088
    ⟨102, of_decide_eq_true rfl⟩ certificateBranch239 certificateBranch240
    (by decide +kernel) certificateBranch239Checked certificateBranch240Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch236 : Certificate 149 1467 991 :=
  .split ⟨64, of_decide_eq_true rfl⟩ certificateBranch237
    certificateBranch238

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch236Checked : Certificate.checkMask projection candidates clauses
    546368257863841401234410861888965564988130304
    3639620403353113194001127417008630853271584
    certificateBranch236 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257863841401234410861888965564988130304
    3639620403353113194001127417008630853271584
    546368257863841401234410880335709638697681920
    3639620403353113194001145863752704562823200
    ⟨64, of_decide_eq_true rfl⟩ certificateBranch237 certificateBranch238
    (by decide +kernel) certificateBranch237Checked certificateBranch238Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch234 : Certificate 149 1467 991 :=
  .split ⟨92, of_decide_eq_true rfl⟩ certificateBranch235
    certificateBranch236

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch234Checked : Certificate.checkMask projection candidates clauses
    546368257863841396282650704747444465391633408
    3639620403353113194001127417008630853271584
    certificateBranch234 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257863841396282650704747444465391633408
    3639620403353113194001127417008630853271584
    546368257863841401234410861888965564988130304
    3639620403353118145761284558529730449768480
    ⟨92, of_decide_eq_true rfl⟩ certificateBranch235 certificateBranch236
    (by decide +kernel) certificateBranch235Checked certificateBranch236Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch232 : Certificate 149 1467 991 :=
  .split ⟨110, of_decide_eq_true rfl⟩ certificateBranch233
    certificateBranch234

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch232Checked : Certificate.checkMask projection candidates clauses
    546368257862543322068016997840311841309328384
    3639620403353113194001127417008630853271584
    certificateBranch232 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862543322068016997840311841309328384
    3639620403353113194001127417008630853271584
    546368257863841396282650704747444465391633408
    3639620404651187408634834324141254935576608
    ⟨110, of_decide_eq_true rfl⟩ certificateBranch233 certificateBranch234
    (by decide +kernel) certificateBranch233Checked certificateBranch234Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch230 : Certificate 149 1467 991 :=
  .split ⟨10, of_decide_eq_true rfl⟩ certificateBranch231
    certificateBranch232

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch230Checked : Certificate.checkMask projection candidates clauses
    546368257862543322068016997840311841309327360
    3639620403353113194001127417008630853271584
    certificateBranch230 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862543322068016997840311841309327360
    3639620403353113194001127417008630853271584
    546368257862543322068016997840311841309328384
    3639620403353113194001127417008630853272608
    ⟨10, of_decide_eq_true rfl⟩ certificateBranch231 certificateBranch232
    (by decide +kernel) certificateBranch231Checked certificateBranch232Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert285 : Certificate 149 1467 991 :=
  .split ⟨106, of_decide_eq_true rfl⟩ certificateBranch229
    certificateBranch230

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert285Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052304183296
    3639620403353113194001127417008630853271584
    cert285 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052304183296
    3639620403353113194001127417008630853271584
    546368257862543322068016997840311841309327360
    3639620403434242832415734098704419858415648
    ⟨106, of_decide_eq_true rfl⟩ certificateBranch229 certificateBranch230
    (by decide +kernel) certificateBranch229Checked certificateBranch230Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert283 : Certificate 149 1467 991 :=
  .split ⟨27, of_decide_eq_true rfl⟩ cert284
    cert285

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert283Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    3639620403353113194001127417008630853271584
    cert283 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    3639620403353113194001127417008630853271584
    546368257862462192429602391158616052304183296
    3639620403353113194001127417008630987489312
    ⟨27, of_decide_eq_true rfl⟩ cert284 cert285
    (by decide +kernel) cert284Checked cert285Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert286 : Certificate 149 1467 991 :=
  (.reject ⟨696, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert286Checked : Certificate.checkMask projection candidates clauses
    546368428003645652898834122845919768054071296
    3639450262169652724769395729704914969165856
    cert286 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert282 : Certificate 149 1467 991 :=
  .split ⟨127, of_decide_eq_true rfl⟩ cert283
    cert286

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert282Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    3639450262169652724769395729704914969165856
    cert282 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    3639450262169652724769395729704914969165856
    546368428003645652898834122845919768054071296
    3639620403353113194001127417008630853271584
    ⟨127, of_decide_eq_true rfl⟩ cert283 cert286
    (by decide +kernel) cert283Checked cert286Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert287 : Certificate 149 1467 991 :=
  (.reject ⟨650, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert287Checked : Certificate.checkMask projection candidates clauses
    546368260520918183999434136966230172730654720
    3639447603713661154937649922090794408476704
    cert287 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert281 : Certificate 149 1467 991 :=
  .split ⟨121, of_decide_eq_true rfl⟩ cert282
    cert287

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert281Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    3639447603713661154937649922090794408476704
    cert281 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    3639447603713661154937649922090794408476704
    546368260520918183999434136966230172730654720
    3639450262169652724769395729704914969165856
    ⟨121, of_decide_eq_true rfl⟩ cert282 cert287
    (by decide +kernel) cert282Checked cert287Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert288 : Certificate 149 1467 991 :=
  (.reject ⟨307, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert288Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391163119651797336064
    3639447603713661154937649917587194781106208
    cert288 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert280 : Certificate 149 1467 991 :=
  .split ⟨52, of_decide_eq_true rfl⟩ cert281
    cert288

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert280Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    3639447603713661154937649917587194781106208
    cert280 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    3639447603713661154937649917587194781106208
    546368257862462192429602391163119651797336064
    3639447603713661154937649922090794408476704
    ⟨52, of_decide_eq_true rfl⟩ cert281 cert288
    (by decide +kernel) cert281Checked cert288Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert289 : Certificate 149 1467 991 :=
  (.reject ⟨21, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert289Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965600
    3639447603713661154937649917587194781106176
    cert289 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert279 : Certificate 149 1467 991 :=
  .split ⟨5, of_decide_eq_true rfl⟩ cert280
    cert289

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert279Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    3639447603713661154937649917587194781106176
    cert279 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    3639447603713661154937649917587194781106176
    546368257862462192429602391158616052169965600
    3639447603713661154937649917587194781106208
    ⟨5, of_decide_eq_true rfl⟩ cert280 cert289
    (by decide +kernel) cert280Checked cert289Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert290 : Certificate 149 1467 991 :=
  (.reject ⟨576, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert290Checked : Certificate.checkMask projection candidates clauses
    546368257862786710983260817885399208190541824
    3639447603389142601279223190804038760529920
    cert290 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert278 : Certificate 149 1467 991 :=
  .split ⟨108, of_decide_eq_true rfl⟩ cert279
    cert290

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert278Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    3639447603389142601279223190804038760529920
    cert278 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    3639447603389142601279223190804038760529920
    546368257862786710983260817885399208190541824
    3639447603713661154937649917587194781106176
    ⟨108, of_decide_eq_true rfl⟩ cert279 cert290
    (by decide +kernel) cert279Checked cert290Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert291 : Certificate 149 1467 991 :=
  (.reject ⟨571, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert291Checked : Certificate.checkMask projection candidates clauses
    546368257862624451706431604522007630180253696
    3639447603226883324450009827412460750241792
    cert291 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert277 : Certificate 149 1467 991 :=
  .split ⟨107, of_decide_eq_true rfl⟩ cert278
    cert291

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert277Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    3639447603226883324450009827412460750241792
    cert277 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    3639447603226883324450009827412460750241792
    546368257862624451706431604522007630180253696
    3639447603389142601279223190804038760529920
    ⟨107, of_decide_eq_true rfl⟩ cert278 cert291
    (by decide +kernel) cert278Checked cert291Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert292 : Certificate 149 1467 991 :=
  (.reject ⟨235, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert292Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158624848262987776
    3639447603226883324450009827403664657219584
    cert292 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert276 : Certificate 149 1467 991 :=
  .split ⟨43, of_decide_eq_true rfl⟩ cert277
    cert292

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert276Checked : Certificate.checkMask projection candidates clauses
    546368257862462192429602391158616052169965568
    3639447603226883324450009827403664657219584
    cert276 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368257862462192429602391158616052169965568
    3639447603226883324450009827403664657219584
    546368257862462192429602391158624848262987776
    3639447603226883324450009827412460750241792
    ⟨43, of_decide_eq_true rfl⟩ cert277 cert292
    (by decide +kernel) cert277Checked cert292Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch241 : Certificate 149 1467 991 :=
  (.reject ⟨86, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch241Checked : Certificate.checkMask projection candidates clauses
    546368598144829113368065854533223483938177024
    3639107320859962385986694026748822565421056
    certificateBranch241 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch252 : Certificate 149 1467 991 :=
  (.split ⟨5, of_decide_eq_true rfl⟩
    (.split ⟨52, of_decide_eq_true rfl⟩
      (.split ⟨56, of_decide_eq_true rfl⟩
        (.split ⟨6, of_decide_eq_true rfl⟩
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
                              (.split ⟨123, of_decide_eq_true rfl⟩
                                (.split ⟨78, of_decide_eq_true rfl⟩
                                  (.split ⟨72, of_decide_eq_true rfl⟩
                                    (.split ⟨138, of_decide_eq_true rfl⟩
                                      (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨480, of_decide_eq_true rfl⟩)
                                        (.accept ⟨488, of_decide_eq_true rfl⟩))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨496, of_decide_eq_true rfl⟩)
                                        (.accept ⟨504, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨628, of_decide_eq_true rfl⟩)
                                        (.accept ⟨636, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨729, of_decide_eq_true rfl⟩)
                                        (.accept ⟨737, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨644, of_decide_eq_true rfl⟩)
                                        (.accept ⟨652, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨741, of_decide_eq_true rfl⟩)
                                        (.accept ⟨749, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))))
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
            (.split ⟨69, of_decide_eq_true rfl⟩
              (.split ⟨11, of_decide_eq_true rfl⟩
                (.split ⟨123, of_decide_eq_true rfl⟩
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
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨508, of_decide_eq_true rfl⟩)
                                        (.accept ⟨534, of_decide_eq_true rfl⟩))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨656, of_decide_eq_true rfl⟩)
                                        (.accept ⟨665, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨753, of_decide_eq_true rfl⟩)
                                        (.accept ⟨760, of_decide_eq_true rfl⟩))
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
                                        (.accept ⟨546, of_decide_eq_true rfl⟩)
                                        (.accept ⟨558, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨596, of_decide_eq_true rfl⟩)
                                        (.accept ⟨604, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨570, of_decide_eq_true rfl⟩)
                                        (.accept ⟨588, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨612, of_decide_eq_true rfl⟩)
                                        (.accept ⟨620, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                                      (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨669, of_decide_eq_true rfl⟩)
                                        (.accept ⟨681, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨701, of_decide_eq_true rfl⟩)
                                        (.accept ⟨708, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨764, of_decide_eq_true rfl⟩)
                                        (.accept ⟨776, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨795, of_decide_eq_true rfl⟩)
                                        (.accept ⟨802, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨691, of_decide_eq_true rfl⟩)
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨715, of_decide_eq_true rfl⟩)
                                        (.accept ⟨722, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨783, of_decide_eq_true rfl⟩)
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨809, of_decide_eq_true rfl⟩)
                                        (.accept ⟨816, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))))))
                                  (.reject ⟨743, of_decide_eq_true rfl⟩))
                                (.reject ⟨13, of_decide_eq_true rfl⟩))
                              (.reject ⟨511, of_decide_eq_true rfl⟩))
                            (.reject ⟨358, of_decide_eq_true rfl⟩))
                          (.reject ⟨300, of_decide_eq_true rfl⟩))
                        (.reject ⟨384, of_decide_eq_true rfl⟩))
                      (.reject ⟨131, of_decide_eq_true rfl⟩))
                    (.reject ⟨123, of_decide_eq_true rfl⟩))
                  (.split ⟨51, of_decide_eq_true rfl⟩
                    (.reject ⟨660, of_decide_eq_true rfl⟩)
                    (.split ⟨98, of_decide_eq_true rfl⟩
                      (.split ⟨7, of_decide_eq_true rfl⟩
                        (.split ⟨87, of_decide_eq_true rfl⟩
                          (.split ⟨4, of_decide_eq_true rfl⟩
                            (.split ⟨29, of_decide_eq_true rfl⟩
                              (.split ⟨72, of_decide_eq_true rfl⟩
                                (.split ⟨84, of_decide_eq_true rfl⟩
                                  (.split ⟨120, of_decide_eq_true rfl⟩
                                    (.split ⟨138, of_decide_eq_true rfl⟩
                                      (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨515, of_decide_eq_true rfl⟩)
                                        (.accept ⟨538, of_decide_eq_true rfl⟩))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                                        (.reject ⟨496, of_decide_eq_true rfl⟩))
                                      (.reject ⟨742, of_decide_eq_true rfl⟩))
                                    (.reject ⟨642, of_decide_eq_true rfl⟩))
                                  (.reject ⟨439, of_decide_eq_true rfl⟩))
                                (.reject ⟨359, of_decide_eq_true rfl⟩))
                              (.reject ⟨153, of_decide_eq_true rfl⟩))
                            (.reject ⟨12, of_decide_eq_true rfl⟩))
                          (.reject ⟨138, of_decide_eq_true rfl⟩))
                        (.reject ⟨28, of_decide_eq_true rfl⟩))
                      (.split ⟨92, of_decide_eq_true rfl⟩
                        (.split ⟨25, of_decide_eq_true rfl⟩
                          (.split ⟨64, of_decide_eq_true rfl⟩
                            (.split ⟨72, of_decide_eq_true rfl⟩
                              (.split ⟨138, of_decide_eq_true rfl⟩
                                (.split ⟨87, of_decide_eq_true rfl⟩
                                  (.split ⟨4, of_decide_eq_true rfl⟩
                                    (.split ⟨84, of_decide_eq_true rfl⟩
                                      (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨550, of_decide_eq_true rfl⟩)
                                        (.accept ⟨562, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨600, of_decide_eq_true rfl⟩)
                                        (.accept ⟨608, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                      (.reject ⟨439, of_decide_eq_true rfl⟩))
                                    (.reject ⟨12, of_decide_eq_true rfl⟩))
                                  (.split ⟨86, of_decide_eq_true rfl⟩
                                    (.reject ⟨455, of_decide_eq_true rfl⟩)
                                    (.split ⟨7, of_decide_eq_true rfl⟩
                                      (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨574, of_decide_eq_true rfl⟩)
                                        (.accept ⟨592, of_decide_eq_true rfl⟩))
                                      (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨616, of_decide_eq_true rfl⟩)
                                        (.accept ⟨624, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))))
                                (.reject ⟨741, of_decide_eq_true rfl⟩))
                              (.reject ⟨357, of_decide_eq_true rfl⟩))
                            (.reject ⟨348, of_decide_eq_true rfl⟩))
                          (.reject ⟨115, of_decide_eq_true rfl⟩))
                        (.split ⟨64, of_decide_eq_true rfl⟩
                          (.reject ⟨493, of_decide_eq_true rfl⟩)
                          (.split ⟨138, of_decide_eq_true rfl⟩
                            (.reject ⟨496, of_decide_eq_true rfl⟩)
                            (.split ⟨115, of_decide_eq_true rfl⟩
                              (.reject ⟨104, of_decide_eq_true rfl⟩)
                              (.split ⟨71, of_decide_eq_true rfl⟩
                                (.reject ⟨617, of_decide_eq_true rfl⟩)
                                (.split ⟨87, of_decide_eq_true rfl⟩
                                  (.split ⟨4, of_decide_eq_true rfl⟩
                                    (.split ⟨72, of_decide_eq_true rfl⟩
                                      (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨672, of_decide_eq_true rfl⟩)
                                        (.accept ⟨684, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨704, of_decide_eq_true rfl⟩)
                                        (.accept ⟨711, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨767, of_decide_eq_true rfl⟩)
                                        (.accept ⟨779, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨798, of_decide_eq_true rfl⟩)
                                        (.accept ⟨805, of_decide_eq_true rfl⟩))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨381, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                      (.reject ⟨359, of_decide_eq_true rfl⟩))
                                    (.reject ⟨12, of_decide_eq_true rfl⟩))
                                  (.split ⟨86, of_decide_eq_true rfl⟩
                                    (.reject ⟨455, of_decide_eq_true rfl⟩)
                                    (.split ⟨7, of_decide_eq_true rfl⟩
                                      (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨694, of_decide_eq_true rfl⟩)
                                        (.accept ⟨786, of_decide_eq_true rfl⟩))
                                        (.reject ⟨489, of_decide_eq_true rfl⟩))
                                      (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨72, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨718, of_decide_eq_true rfl⟩)
                                        (.accept ⟨725, of_decide_eq_true rfl⟩))
                                        (.reject ⟨357, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨812, of_decide_eq_true rfl⟩)
                                        (.accept ⟨819, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨164, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))))))))))))
                (.reject ⟨501, of_decide_eq_true rfl⟩))
              (.split ⟨11, of_decide_eq_true rfl⟩
                (.reject ⟨266, of_decide_eq_true rfl⟩)
                (.split ⟨7, of_decide_eq_true rfl⟩
                  (.split ⟨84, of_decide_eq_true rfl⟩
                    (.split ⟨68, of_decide_eq_true rfl⟩
                      (.reject ⟨267, of_decide_eq_true rfl⟩)
                      (.split ⟨72, of_decide_eq_true rfl⟩
                        (.split ⟨123, of_decide_eq_true rfl⟩
                          (.split ⟨86, of_decide_eq_true rfl⟩
                            (.split ⟨98, of_decide_eq_true rfl⟩
                              (.split ⟨92, of_decide_eq_true rfl⟩
                                (.split ⟨25, of_decide_eq_true rfl⟩
                                  (.split ⟨38, of_decide_eq_true rfl⟩
                                    (.split ⟨17, of_decide_eq_true rfl⟩
                                      (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨523, of_decide_eq_true rfl⟩)
                                        (.reject ⟨138, of_decide_eq_true rfl⟩))
                                      (.reject ⟨131, of_decide_eq_true rfl⟩))
                                    (.reject ⟨123, of_decide_eq_true rfl⟩))
                                  (.reject ⟨115, of_decide_eq_true rfl⟩))
                                (.reject ⟨82, of_decide_eq_true rfl⟩))
                              (.reject ⟨44, of_decide_eq_true rfl⟩))
                            (.reject ⟨39, of_decide_eq_true rfl⟩))
                          (.split ⟨51, of_decide_eq_true rfl⟩
                            (.reject ⟨660, of_decide_eq_true rfl⟩)
                            (.split ⟨98, of_decide_eq_true rfl⟩
                              (.split ⟨87, of_decide_eq_true rfl⟩
                                (.split ⟨4, of_decide_eq_true rfl⟩
                                  (.split ⟨29, of_decide_eq_true rfl⟩
                                    (.split ⟨86, of_decide_eq_true rfl⟩
                                      (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨120, of_decide_eq_true rfl⟩
                                        (.split ⟨138, of_decide_eq_true rfl⟩
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨527, of_decide_eq_true rfl⟩)
                                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                                        (.reject ⟨496, of_decide_eq_true rfl⟩))
                                        (.reject ⟨742, of_decide_eq_true rfl⟩))
                                        (.reject ⟨642, of_decide_eq_true rfl⟩))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨510, of_decide_eq_true rfl⟩))
                                      (.reject ⟨268, of_decide_eq_true rfl⟩))
                                    (.reject ⟨153, of_decide_eq_true rfl⟩))
                                  (.reject ⟨12, of_decide_eq_true rfl⟩))
                                (.reject ⟨138, of_decide_eq_true rfl⟩))
                              (.split ⟨92, of_decide_eq_true rfl⟩
                                (.split ⟨25, of_decide_eq_true rfl⟩
                                  (.split ⟨64, of_decide_eq_true rfl⟩
                                    (.split ⟨138, of_decide_eq_true rfl⟩
                                      (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.reject ⟨534, of_decide_eq_true rfl⟩)
                                        (.split ⟨32, of_decide_eq_true rfl⟩
                                        (.reject ⟨382, of_decide_eq_true rfl⟩)
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.reject ⟨383, of_decide_eq_true rfl⟩)
                                        (.split ⟨112, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨510, of_decide_eq_true rfl⟩)
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.reject ⟨268, of_decide_eq_true rfl⟩)
                                        (.accept ⟨581, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨302, of_decide_eq_true rfl⟩)))))
                                      (.reject ⟨741, of_decide_eq_true rfl⟩))
                                    (.reject ⟨348, of_decide_eq_true rfl⟩))
                                  (.reject ⟨115, of_decide_eq_true rfl⟩))
                                (.split ⟨64, of_decide_eq_true rfl⟩
                                  (.reject ⟨493, of_decide_eq_true rfl⟩)
                                  (.split ⟨138, of_decide_eq_true rfl⟩
                                    (.reject ⟨496, of_decide_eq_true rfl⟩)
                                    (.split ⟨115, of_decide_eq_true rfl⟩
                                      (.reject ⟨104, of_decide_eq_true rfl⟩)
                                      (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨617, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨676, of_decide_eq_true rfl⟩)
                                        (.accept ⟨771, of_decide_eq_true rfl⟩))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨510, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.reject ⟨703, of_decide_eq_true rfl⟩))))))))))
                        (.reject ⟨355, of_decide_eq_true rfl⟩)))
                    (.reject ⟨38, of_decide_eq_true rfl⟩))
                  (.reject ⟨36, of_decide_eq_true rfl⟩)))))
          (.reject ⟨23, of_decide_eq_true rfl⟩))
        (.reject ⟨328, of_decide_eq_true rfl⟩))
      (.reject ⟨307, of_decide_eq_true rfl⟩))
    (.reject ⟨21, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch252Checked : Certificate.checkMask projection candidates clauses
    546368598144829113368066002107176073614589952
    92842093432305790712171434509210914878918664
    certificateBranch252 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch253 : Certificate 149 1467 991 :=
  (.split ⟨7, of_decide_eq_true rfl⟩
    (.split ⟨115, of_decide_eq_true rfl⟩
      (.reject ⟨85, of_decide_eq_true rfl⟩)
      (.split ⟨77, of_decide_eq_true rfl⟩
        (.split ⟨84, of_decide_eq_true rfl⟩
          (.split ⟨10, of_decide_eq_true rfl⟩
            (.reject ⟨575, of_decide_eq_true rfl⟩)
            (.split ⟨110, of_decide_eq_true rfl⟩
              (.reject ⟨34, of_decide_eq_true rfl⟩)
              (.split ⟨70, of_decide_eq_true rfl⟩
                (.reject ⟨584, of_decide_eq_true rfl⟩)
                (.split ⟨93, of_decide_eq_true rfl⟩
                  (.split ⟨140, of_decide_eq_true rfl⟩
                    (.split ⟨27, of_decide_eq_true rfl⟩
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
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨5, of_decide_eq_true rfl⟩
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨56, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨617, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨484, of_decide_eq_true rfl⟩)
                                        (.accept ⟨492, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨23, of_decide_eq_true rfl⟩))
                                        (.reject ⟨315, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.accept ⟨500, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨56, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨617, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨632, of_decide_eq_true rfl⟩)
                                        (.accept ⟨640, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨23, of_decide_eq_true rfl⟩))
                                        (.reject ⟨315, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.accept ⟨648, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨17, of_decide_eq_true rfl⟩))
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.reject ⟨115, of_decide_eq_true rfl⟩)
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨733, of_decide_eq_true rfl⟩)
                                        (.reject ⟨116, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.accept ⟨745, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))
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
                      (.split ⟨123, of_decide_eq_true rfl⟩
                        (.reject ⟨65, of_decide_eq_true rfl⟩)
                        (.split ⟨95, of_decide_eq_true rfl⟩
                          (.split ⟨124, of_decide_eq_true rfl⟩
                            (.split ⟨51, of_decide_eq_true rfl⟩
                              (.reject ⟨660, of_decide_eq_true rfl⟩)
                              (.split ⟨69, of_decide_eq_true rfl⟩
                                (.split ⟨25, of_decide_eq_true rfl⟩
                                  (.split ⟨5, of_decide_eq_true rfl⟩
                                    (.split ⟨72, of_decide_eq_true rfl⟩
                                      (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.split ⟨98, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨29, of_decide_eq_true rfl⟩
                                        (.split ⟨56, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨617, of_decide_eq_true rfl⟩)
                                        (.split ⟨120, of_decide_eq_true rfl⟩
                                        (.split ⟨138, of_decide_eq_true rfl⟩
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨519, of_decide_eq_true rfl⟩)
                                        (.accept ⟨542, of_decide_eq_true rfl⟩))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.reject ⟨496, of_decide_eq_true rfl⟩))
                                        (.reject ⟨742, of_decide_eq_true rfl⟩))
                                        (.reject ⟨642, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨385, of_decide_eq_true rfl⟩))
                                        (.reject ⟨23, of_decide_eq_true rfl⟩))
                                        (.reject ⟨315, of_decide_eq_true rfl⟩))
                                        (.reject ⟨153, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.reject ⟨138, of_decide_eq_true rfl⟩))
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨138, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨56, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨617, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨554, of_decide_eq_true rfl⟩)
                                        (.accept ⟨566, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨385, of_decide_eq_true rfl⟩))
                                        (.reject ⟨23, of_decide_eq_true rfl⟩))
                                        (.reject ⟨315, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.accept ⟨578, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨741, of_decide_eq_true rfl⟩))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨138, of_decide_eq_true rfl⟩
                                        (.reject ⟨496, of_decide_eq_true rfl⟩)
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨56, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨617, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨675, of_decide_eq_true rfl⟩)
                                        (.accept ⟨687, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨385, of_decide_eq_true rfl⟩))
                                        (.reject ⟨23, of_decide_eq_true rfl⟩))
                                        (.reject ⟨315, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.accept ⟨697, of_decide_eq_true rfl⟩)))))))
                                        (.reject ⟨500, of_decide_eq_true rfl⟩))
                                      (.reject ⟨357, of_decide_eq_true rfl⟩))
                                    (.reject ⟨17, of_decide_eq_true rfl⟩))
                                  (.split ⟨92, of_decide_eq_true rfl⟩
                                    (.reject ⟨115, of_decide_eq_true rfl⟩)
                                    (.split ⟨28, of_decide_eq_true rfl⟩
                                      (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨138, of_decide_eq_true rfl⟩
                                        (.reject ⟨496, of_decide_eq_true rfl⟩)
                                        (.split ⟨98, of_decide_eq_true rfl⟩
                                        (.reject ⟨742, of_decide_eq_true rfl⟩)
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨770, of_decide_eq_true rfl⟩)
                                        (.reject ⟨116, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.accept ⟨789, of_decide_eq_true rfl⟩)))
                                        (.split ⟨56, of_decide_eq_true rfl⟩
                                        (.reject ⟨40, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨41, of_decide_eq_true rfl⟩)
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.reject ⟨116, of_decide_eq_true rfl⟩)
                                        (.accept ⟨790, of_decide_eq_true rfl⟩))))))))
                                      (.reject ⟨148, of_decide_eq_true rfl⟩))))
                                (.split ⟨11, of_decide_eq_true rfl⟩
                                  (.reject ⟨266, of_decide_eq_true rfl⟩)
                                  (.split ⟨68, of_decide_eq_true rfl⟩
                                    (.reject ⟨267, of_decide_eq_true rfl⟩)
                                    (.split ⟨98, of_decide_eq_true rfl⟩
                                      (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨29, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨56, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨72, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨617, of_decide_eq_true rfl⟩)
                                        (.split ⟨120, of_decide_eq_true rfl⟩
                                        (.split ⟨138, of_decide_eq_true rfl⟩
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨530, of_decide_eq_true rfl⟩)
                                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                                        (.reject ⟨496, of_decide_eq_true rfl⟩))
                                        (.reject ⟨742, of_decide_eq_true rfl⟩))
                                        (.reject ⟨642, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨385, of_decide_eq_true rfl⟩))
                                        (.reject ⟨355, of_decide_eq_true rfl⟩))
                                        (.reject ⟨23, of_decide_eq_true rfl⟩))
                                        (.reject ⟨315, of_decide_eq_true rfl⟩))
                                        (.reject ⟨268, of_decide_eq_true rfl⟩))
                                        (.reject ⟨153, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.reject ⟨138, of_decide_eq_true rfl⟩))
                                      (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨4, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨56, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨72, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨138, of_decide_eq_true rfl⟩
                                        (.reject ⟨534, of_decide_eq_true rfl⟩)
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨617, of_decide_eq_true rfl⟩)
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.reject ⟨741, of_decide_eq_true rfl⟩)
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨677, of_decide_eq_true rfl⟩)
                                        (.accept ⟨772, of_decide_eq_true rfl⟩))))))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨385, of_decide_eq_true rfl⟩))
                                        (.reject ⟨355, of_decide_eq_true rfl⟩))
                                        (.reject ⟨23, of_decide_eq_true rfl⟩))
                                        (.reject ⟨315, of_decide_eq_true rfl⟩))
                                        (.reject ⟨268, of_decide_eq_true rfl⟩))
                                        (.reject ⟨12, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨584, of_decide_eq_true rfl⟩)
                                        (.reject ⟨115, of_decide_eq_true rfl⟩))
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨138, of_decide_eq_true rfl⟩
                                        (.reject ⟨496, of_decide_eq_true rfl⟩)
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨701, of_decide_eq_true rfl⟩)
                                        (.accept ⟨791, of_decide_eq_true rfl⟩))))))))))))
                            (.reject ⟨646, of_decide_eq_true rfl⟩))
                          (.reject ⟨508, of_decide_eq_true rfl⟩))))
                    (.reject ⟨749, of_decide_eq_true rfl⟩))
                  (.reject ⟨352, of_decide_eq_true rfl⟩)))))
          (.reject ⟨441, of_decide_eq_true rfl⟩))
        (.reject ⟨379, of_decide_eq_true rfl⟩)))
    (.reject ⟨30, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch253Checked : Certificate.checkMask projection candidates clauses
    546368598145153631921724428833959229635166208
    92842093431981272158513007782427758858342408
    certificateBranch253 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch251 : Certificate 149 1467 991 :=
  .split ⟨108, of_decide_eq_true rfl⟩ certificateBranch252
    certificateBranch253

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch251Checked : Certificate.checkMask projection candidates clauses
    546368598144829113368066002107176073614589952
    92842093431981272158513007782427758858342408
    certificateBranch251 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368598144829113368066002107176073614589952
    92842093431981272158513007782427758858342408
    546368598145153631921724428833959229635166208
    92842093432305790712171434509210914878918664
    ⟨108, of_decide_eq_true rfl⟩ certificateBranch252 certificateBranch253
    (by decide +kernel) certificateBranch252Checked certificateBranch253Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch254 : Certificate 149 1467 991 :=
  (.reject ⟨759, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch254Checked : Certificate.checkMask projection candidates clauses
    635571578938951605934208875197769519638511616
    3639112637858779592370134691834312834420744
    certificateBranch254 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch250 : Certificate 149 1467 991 :=
  .split ⟨146, of_decide_eq_true rfl⟩ certificateBranch251
    certificateBranch254

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch250Checked : Certificate.checkMask projection candidates clauses
    546368598144829113368066002107176073614589952
    3639112637858779592370134691834312834420744
    certificateBranch250 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368598144829113368066002107176073614589952
    3639112637858779592370134691834312834420744
    635571578938951605934208875197769519638511616
    92842093431981272158513007782427758858342408
    ⟨146, of_decide_eq_true rfl⟩ certificateBranch251 certificateBranch254
    (by decide +kernel) certificateBranch251Checked certificateBranch254Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch255 : Certificate 149 1467 991 :=
  (.reject ⟨653, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch255Checked : Certificate.checkMask projection candidates clauses
    546368603461741096507729493722404314735968256
    3639107320946796452706643076606071713042440
    certificateBranch255 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch249 : Certificate 149 1467 991 :=
  .split ⟨122, of_decide_eq_true rfl⟩ certificateBranch250
    certificateBranch255

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch249Checked : Certificate.checkMask projection candidates clauses
    546368598144829113368066002107176073614589952
    3639107320946796452706643076606071713042440
    certificateBranch249 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368598144829113368066002107176073614589952
    3639107320946796452706643076606071713042440
    546368603461741096507729493722404314735968256
    3639112637858779592370134691834312834420744
    ⟨122, of_decide_eq_true rfl⟩ certificateBranch250 certificateBranch255
    (by decide +kernel) certificateBranch250Checked certificateBranch255Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch256 : Certificate 149 1467 991 :=
  (.reject ⟨700, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch256Checked : Certificate.checkMask projection candidates clauses
    546368598144829113368066002107176073614594048
    3639107320946796452706643076606071713038344
    certificateBranch256 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch248 : Certificate 149 1467 991 :=
  .split ⟨12, of_decide_eq_true rfl⟩ certificateBranch249
    certificateBranch256

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch248Checked : Certificate.checkMask projection candidates clauses
    546368598144829113368066002107176073614589952
    3639107320946796452706643076606071713038344
    certificateBranch248 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368598144829113368066002107176073614589952
    3639107320946796452706643076606071713038344
    546368598144829113368066002107176073614594048
    3639107320946796452706643076606071713042440
    ⟨12, of_decide_eq_true rfl⟩ certificateBranch249 certificateBranch256
    (by decide +kernel) certificateBranch249Checked certificateBranch256Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch257 : Certificate 149 1467 991 :=
  (.reject ⟨698, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch257Checked : Certificate.checkMask projection candidates clauses
    546368598144829113368066002107176073614589960
    3639107320946796452706643076606071713038336
    certificateBranch257 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch247 : Certificate 149 1467 991 :=
  .split ⟨3, of_decide_eq_true rfl⟩ certificateBranch248
    certificateBranch257

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch247Checked : Certificate.checkMask projection candidates clauses
    546368598144829113368066002107176073614589952
    3639107320946796452706643076606071713038336
    certificateBranch247 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368598144829113368066002107176073614589952
    3639107320946796452706643076606071713038336
    546368598144829113368066002107176073614589960
    3639107320946796452706643076606071713038344
    ⟨3, of_decide_eq_true rfl⟩ certificateBranch248 certificateBranch257
    (by decide +kernel) certificateBranch248Checked certificateBranch257Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch258 : Certificate 149 1467 991 :=
  (.reject ⟨553, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch258Checked : Certificate.checkMask projection candidates clauses
    546368598144910243006480608788871862619734016
    3639107320865666814292036394910282707894272
    certificateBranch258 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch246 : Certificate 149 1467 991 :=
  .split ⟨106, of_decide_eq_true rfl⟩ certificateBranch247
    certificateBranch258

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch246Checked : Certificate.checkMask projection candidates clauses
    546368598144829113368066002107176073614589952
    3639107320865666814292036394910282707894272
    certificateBranch246 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    546368598144829113368066002107176073614589952
    3639107320865666814292036394910282707894272
    546368598144910243006480608788871862619734016
    3639107320946796452706643076606071713038336
    ⟨106, of_decide_eq_true rfl⟩ certificateBranch247 certificateBranch258
    (by decide +kernel) certificateBranch247Checked certificateBranch258Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch259 : Certificate 149 1467 991 :=
  (.reject ⟨538, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch259Checked : Certificate.checkMask projection candidates clauses
    546368598144829747193366116221876821966192640
    3639107320865032988991922280209534356291584
    certificateBranch259 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
