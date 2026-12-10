/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateTable.Coverage6

/-! # Coverage certificate for the topology profiles -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert158 : Certificate 149 1467 991 :=
  (.reject ⟨302, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert158Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772808662751461769216
    89551526972162864757950740823771257323399828
    cert158 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert150 : Certificate 149 1467 991 :=
  .split ⟨50, of_decide_eq_true rfl⟩ cert151
    cert158

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert150Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851554926592
    89551526972162864757950740823771257323399828
    cert150 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851554926592
    89551526972162864757950740823771257323399828
    583306421380553007254660772808662751461769216
    89551526972162864757950740824897157230242452
    ⟨50, of_decide_eq_true rfl⟩ cert151 cert158
    (by decide +kernel) cert151Checked cert158Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert159 : Certificate 149 1467 991 :=
  (.split ⟨86, of_decide_eq_true rfl⟩
    (.split ⟨42, of_decide_eq_true rfl⟩
      (.split ⟨87, of_decide_eq_true rfl⟩
        (.split ⟨84, of_decide_eq_true rfl⟩
          (.split ⟨26, of_decide_eq_true rfl⟩
            (.reject ⟨759, of_decide_eq_true rfl⟩)
            (.split ⟨65, of_decide_eq_true rfl⟩
              (.reject ⟨119, of_decide_eq_true rfl⟩)
              (.split ⟨34, of_decide_eq_true rfl⟩
                (.reject ⟨760, of_decide_eq_true rfl⟩)
                (.split ⟨136, of_decide_eq_true rfl⟩
                  (.reject ⟨765, of_decide_eq_true rfl⟩)
                  (.split ⟨134, of_decide_eq_true rfl⟩
                    (.reject ⟨733, of_decide_eq_true rfl⟩)
                    (.split ⟨68, of_decide_eq_true rfl⟩
                      (.reject ⟨723, of_decide_eq_true rfl⟩)
                      (.split ⟨101, of_decide_eq_true rfl⟩
                        (.reject ⟨725, of_decide_eq_true rfl⟩)
                        (.split ⟨135, of_decide_eq_true rfl⟩
                          (.reject ⟨542, of_decide_eq_true rfl⟩)
                          (.split ⟨90, of_decide_eq_true rfl⟩
                            (.split ⟨24, of_decide_eq_true rfl⟩
                              (.split ⟨119, of_decide_eq_true rfl⟩
                                (.split ⟨111, of_decide_eq_true rfl⟩
                                  (.split ⟨48, of_decide_eq_true rfl⟩
                                    (.split ⟨108, of_decide_eq_true rfl⟩
                                      (.split ⟨5, of_decide_eq_true rfl⟩
                                        (.split ⟨52, of_decide_eq_true rfl⟩
                                        (.split ⟨97, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨82, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨63, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨1201, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1202, of_decide_eq_true rfl⟩))
                                        (.reject ⟨345, of_decide_eq_true rfl⟩))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨1247, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1248, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨536, of_decide_eq_true rfl⟩))
                                        (.reject ⟨434, of_decide_eq_true rfl⟩))
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.reject ⟨115, of_decide_eq_true rfl⟩)
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨63, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1319, of_decide_eq_true rfl⟩)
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
                                        (.accept ⟨1320, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1395, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨622, of_decide_eq_true rfl⟩))
                                        (.reject ⟨556, of_decide_eq_true rfl⟩))
                                        (.reject ⟨175, of_decide_eq_true rfl⟩))
                                        (.reject ⟨363, of_decide_eq_true rfl⟩))
                                        (.reject ⟨366, of_decide_eq_true rfl⟩))
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨524, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.reject ⟨525, of_decide_eq_true rfl⟩)
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.reject ⟨526, of_decide_eq_true rfl⟩)
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨63, of_decide_eq_true rfl⟩
                                        (.reject ⟨349, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.accept ⟨1249, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1321, of_decide_eq_true rfl⟩))
                                        (.reject ⟨552, of_decide_eq_true rfl⟩))
                                        (.reject ⟨187, of_decide_eq_true rfl⟩))
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.reject ⟨536, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1396, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨541, of_decide_eq_true rfl⟩))))))))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨523, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨307, of_decide_eq_true rfl⟩))
                                        (.reject ⟨21, of_decide_eq_true rfl⟩))
                                      (.split ⟨77, of_decide_eq_true rfl⟩
                                        (.split ⟨12, of_decide_eq_true rfl⟩
                                        (.split ⟨3, of_decide_eq_true rfl⟩
                                        (.split ⟨10, of_decide_eq_true rfl⟩
                                        (.reject ⟨575, of_decide_eq_true rfl⟩)
                                        (.split ⟨110, of_decide_eq_true rfl⟩
                                        (.reject ⟨34, of_decide_eq_true rfl⟩)
                                        (.split ⟨70, of_decide_eq_true rfl⟩
                                        (.reject ⟨584, of_decide_eq_true rfl⟩)
                                        (.split ⟨93, of_decide_eq_true rfl⟩
                                        (.split ⟨107, of_decide_eq_true rfl⟩
                                        (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨140, of_decide_eq_true rfl⟩
                                        (.split ⟨97, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨82, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨118, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨5, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨63, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨1203, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1204, of_decide_eq_true rfl⟩))
                                        (.reject ⟨345, of_decide_eq_true rfl⟩))
                                        (.reject ⟨348, of_decide_eq_true rfl⟩))
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨1251, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1252, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨536, of_decide_eq_true rfl⟩))
                                        (.reject ⟨434, of_decide_eq_true rfl⟩))
                                        (.reject ⟨17, of_decide_eq_true rfl⟩))
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.reject ⟨115, of_decide_eq_true rfl⟩)
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.split ⟨63, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1323, of_decide_eq_true rfl⟩)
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
                                        (.accept ⟨1324, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1401, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨635, of_decide_eq_true rfl⟩))
                                        (.reject ⟨622, of_decide_eq_true rfl⟩))
                                        (.reject ⟨556, of_decide_eq_true rfl⟩))
                                        (.reject ⟨175, of_decide_eq_true rfl⟩))
                                        (.reject ⟨363, of_decide_eq_true rfl⟩))
                                        (.reject ⟨366, of_decide_eq_true rfl⟩))
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨524, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.reject ⟨525, of_decide_eq_true rfl⟩)
                                        (.split ⟨92, of_decide_eq_true rfl⟩
                                        (.reject ⟨526, of_decide_eq_true rfl⟩)
                                        (.split ⟨64, of_decide_eq_true rfl⟩
                                        (.reject ⟨493, of_decide_eq_true rfl⟩)
                                        (.split ⟨63, of_decide_eq_true rfl⟩
                                        (.reject ⟨349, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨25, of_decide_eq_true rfl⟩
                                        (.split ⟨5, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨73, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨83, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1253, of_decide_eq_true rfl⟩)
                                        (.reject ⟨536, of_decide_eq_true rfl⟩))
                                        (.reject ⟨434, of_decide_eq_true rfl⟩))
                                        (.reject ⟨175, of_decide_eq_true rfl⟩))
                                        (.reject ⟨363, of_decide_eq_true rfl⟩))
                                        (.reject ⟨367, of_decide_eq_true rfl⟩))
                                        (.reject ⟨17, of_decide_eq_true rfl⟩))
                                        (.split ⟨28, of_decide_eq_true rfl⟩
                                        (.split ⟨99, of_decide_eq_true rfl⟩
                                        (.accept ⟨1325, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1402, of_decide_eq_true rfl⟩))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨541, of_decide_eq_true rfl⟩))))))))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨523, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨749, of_decide_eq_true rfl⟩))
                                        (.reject ⟨653, of_decide_eq_true rfl⟩))
                                        (.reject ⟨589, of_decide_eq_true rfl⟩))
                                        (.reject ⟨352, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨8, of_decide_eq_true rfl⟩))
                                        (.reject ⟨51, of_decide_eq_true rfl⟩))
                                        (.reject ⟨379, of_decide_eq_true rfl⟩)))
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
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨96, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.reject ⟨525, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.split ⟨37, of_decide_eq_true rfl⟩
                                        (.reject ⟨614, of_decide_eq_true rfl⟩)
                                        (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨108, of_decide_eq_true rfl⟩
                                        (.split ⟨5, of_decide_eq_true rfl⟩
                                        (.split ⟨52, of_decide_eq_true rfl⟩
                                        (.split ⟨24, of_decide_eq_true rfl⟩
                                        (.accept ⟨1398, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1399, of_decide_eq_true rfl⟩))
                                        (.reject ⟨307, of_decide_eq_true rfl⟩))
                                        (.reject ⟨21, of_decide_eq_true rfl⟩))
                                        (.split ⟨77, of_decide_eq_true rfl⟩
                                        (.split ⟨12, of_decide_eq_true rfl⟩
                                        (.split ⟨3, of_decide_eq_true rfl⟩
                                        (.split ⟨10, of_decide_eq_true rfl⟩
                                        (.reject ⟨575, of_decide_eq_true rfl⟩)
                                        (.split ⟨110, of_decide_eq_true rfl⟩
                                        (.reject ⟨34, of_decide_eq_true rfl⟩)
                                        (.split ⟨24, of_decide_eq_true rfl⟩
                                        (.reject ⟨577, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1403, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨8, of_decide_eq_true rfl⟩))
                                        (.reject ⟨51, of_decide_eq_true rfl⟩))
                                        (.reject ⟨379, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨306, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨303, of_decide_eq_true rfl⟩))
                                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨615, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨541, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨514, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨191, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨468, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨148, of_decide_eq_true rfl⟩)))))))))))))))))))
          (.reject ⟨439, of_decide_eq_true rfl⟩))
        (.reject ⟨455, of_decide_eq_true rfl⟩))
      (.reject ⟨225, of_decide_eq_true rfl⟩))
    (.reject ⟨451, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert159Checked : Certificate.checkMask projection candidates clauses
    672509402174675499820803645898130297578848256
    348546178040372191807867733177811299478164
    cert159 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert149 : Certificate 149 1467 991 :=
  .split ⟨146, of_decide_eq_true rfl⟩ cert150
    cert159

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert149Checked : Certificate.checkMask projection candidates clauses
    583306421380553007254660772807536851554926592
    348546178040372191807867733177811299478164
    cert149 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    583306421380553007254660772807536851554926592
    348546178040372191807867733177811299478164
    672509402174675499820803645898130297578848256
    89551526972162864757950740823771257323399828
    ⟨146, of_decide_eq_true rfl⟩ cert150 cert159
    (by decide +kernel) cert150Checked cert159Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert147 : Certificate 149 1467 991 :=
  .split ⟨141, of_decide_eq_true rfl⟩ cert148
    cert149

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert147Checked : Certificate.checkMask projection candidates clauses
    580518828230736679361968808023455806366679040
    348546178040372191807867733177811299478164
    cert147 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828230736679361968808023455806366679040
    348546178040372191807867733177811299478164
    583306421380553007254660772807536851554926592
    3136139327856700084499832517258856487725716
    ⟨141, of_decide_eq_true rfl⟩ cert148 cert149
    (by decide +kernel) cert148Checked cert149Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert145 : Certificate 149 1467 991 :=
  .split ⟨112, of_decide_eq_true rfl⟩ cert146
    cert147

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert145Checked : Certificate.checkMask projection candidates clauses
    580518828225544382503433980394925310037458944
    348546178040372191807867733177811299478164
    cert145 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225544382503433980394925310037458944
    348546178040372191807867733177811299478164
    580518828230736679361968808023455806366679040
    348546183232669050342695361708307628698260
    ⟨112, of_decide_eq_true rfl⟩ cert146 cert147
    (by decide +kernel) cert146Checked cert147Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert143 : Certificate 149 1467 991 :=
  .split ⟨106, of_decide_eq_true rfl⟩ cert144
    cert145

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert143Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521032314880
    348546178040372191807867733177811299478164
    cert143 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521032314880
    348546178040372191807867733177811299478164
    580518828225544382503433980394925310037458944
    348546178121501830222474414873600304622228
    ⟨106, of_decide_eq_true rfl⟩ cert144 cert145
    (by decide +kernel) cert144Checked cert145Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert160 : Certificate 149 1467 991 :=
  (.reject ⟨659, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert160Checked : Certificate.checkMask projection candidates clauses
    580518838859287219144346356943686003275071488
    348535544216405912480884502721329056721556
    cert160 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert142 : Certificate 149 1467 991 :=
  .split ⟨123, of_decide_eq_true rfl⟩ cert143
    cert160

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert142Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521032314880
    348535544216405912480884502721329056721556
    cert142 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521032314880
    348535544216405912480884502721329056721556
    580518838859287219144346356943686003275071488
    348546178040372191807867733177811299478164
    ⟨123, of_decide_eq_true rfl⟩ cert143 cert160
    (by decide +kernel) cert143Checked cert160Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert161 : Certificate 149 1467 991 :=
  (.reject ⟨639, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert161Checked : Certificate.checkMask projection candidates clauses
    580518829554691248649935246617036581312659456
    348534214988410127565011598914268776376980
    cert161 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert141 : Certificate 149 1467 991 :=
  .split ⟨120, of_decide_eq_true rfl⟩ cert142
    cert161

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert141Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521032314880
    348534214988410127565011598914268776376980
    cert141 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521032314880
    348534214988410127565011598914268776376980
    580518829554691248649935246617036581312659456
    348535544216405912480884502721329056721556
    ⟨120, of_decide_eq_true rfl⟩ cert142 cert161
    (by decide +kernel) cert142Checked cert161Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert162 : Certificate 149 1467 991 :=
  (.reject ⟨546, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert162Checked : Certificate.checkMask projection candidates clauses
    580518828225483535274623025383653468283600896
    348534214968127717961359928490321525090964
    cert162 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert140 : Certificate 149 1467 991 :=
  .split ⟨104, of_decide_eq_true rfl⟩ cert141
    cert162

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert140Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521032314880
    348534214968127717961359928490321525090964
    cert140 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521032314880
    348534214968127717961359928490321525090964
    580518828225483535274623025383653468283600896
    348534214988410127565011598914268776376980
    ⟨104, of_decide_eq_true rfl⟩ cert141 cert162
    (by decide +kernel) cert141Checked cert162Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert163 : Certificate 149 1467 991 :=
  (.reject ⟨28, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert163Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521032315008
    348534214968127717961359928490321525090836
    cert163 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert139 : Certificate 149 1467 991 :=
  .split ⟨7, of_decide_eq_true rfl⟩ cert140
    cert163

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert139Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521032314880
    348534214968127717961359928490321525090836
    cert139 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521032314880
    348534214968127717961359928490321525090836
    580518828225463252865019373713229521032315008
    348534214968127717961359928490321525090964
    ⟨7, of_decide_eq_true rfl⟩ cert140 cert163
    (by decide +kernel) cert140Checked cert163Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert164 : Certificate 149 1467 991 :=
  (.reject ⟨532, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert164Checked : Certificate.checkMask projection candidates clauses
    580518828225463569777669430770579895208116224
    348534214967810805311302871139947349289492
    cert164 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert138 : Certificate 149 1467 991 :=
  .split ⟨98, of_decide_eq_true rfl⟩ cert139
    cert164

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert138Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521032314880
    348534214967810805311302871139947349289492
    cert138 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521032314880
    348534214967810805311302871139947349289492
    580518828225463569777669430770579895208116224
    348534214968127717961359928490321525090836
    ⟨98, of_decide_eq_true rfl⟩ cert139 cert164
    (by decide +kernel) cert139Checked cert164Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert165 : Certificate 149 1467 991 :=
  (.reject ⟨341, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert165Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019376019072530246008832
    348534214967810805311300565296938135595540
    cert165 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert137 : Certificate 149 1467 991 :=
  .split ⟨61, of_decide_eq_true rfl⟩ cert138
    cert165

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert137Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521032314880
    348534214967810805311300565296938135595540
    cert137 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521032314880
    348534214967810805311300565296938135595540
    580518828225463252865019376019072530246008832
    348534214967810805311302871139947349289492
    ⟨61, of_decide_eq_true rfl⟩ cert138 cert165
    (by decide +kernel) cert138Checked cert165Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert166 : Certificate 149 1467 991 :=
  (.reject ⟨266, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert166Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019964009039879737966592
    348534214967810805310710269486579429943828
    cert166 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert136 : Certificate 149 1467 991 :=
  .split ⟨69, of_decide_eq_true rfl⟩ cert137
    cert166

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert136Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521032314880
    348534214967810805310710269486579429943828
    cert136 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521032314880
    348534214967810805310710269486579429943828
    580518828225463252865019964009039879737966592
    348534214967810805311300565296938135595540
    ⟨69, of_decide_eq_true rfl⟩ cert137 cert166
    (by decide +kernel) cert137Checked cert166Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert167 : Certificate 149 1467 991 :=
  (.reject ⟨151, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert167Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521569185792
    348534214967810805310710269486578893072916
    cert167 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert135 : Certificate 149 1467 991 :=
  .split ⟨29, of_decide_eq_true rfl⟩ cert136
    cert167

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert135Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521032314880
    348534214967810805310710269486578893072916
    cert135 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521032314880
    348534214967810805310710269486578893072916
    580518828225463252865019373713229521569185792
    348534214967810805310710269486579429943828
    ⟨29, of_decide_eq_true rfl⟩ cert136 cert167
    (by decide +kernel) cert136Checked cert167Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert168 : Certificate 149 1467 991 :=
  (.reject ⟨37, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert168Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521032316928
    348534214967810805310710269486578893070868
    cert168 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert134 : Certificate 149 1467 991 :=
  .split ⟨11, of_decide_eq_true rfl⟩ cert135
    cert168

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert134Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521032314880
    348534214967810805310710269486578893070868
    cert134 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521032314880
    348534214967810805310710269486578893070868
    580518828225463252865019373713229521032316928
    348534214967810805310710269486578893072916
    ⟨11, of_decide_eq_true rfl⟩ cert135 cert168
    (by decide +kernel) cert135Checked cert168Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert169 : Certificate 149 1467 991 :=
  (.reject ⟨0, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert169Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521032314884
    348534214967810805310710269486578893070864
    cert169 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def cert133 : Certificate 149 1467 991 :=
  .split ⟨2, of_decide_eq_true rfl⟩ cert134
    cert169

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem cert133Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521032314880
    348534214967810805310710269486578893070864
    cert133 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521032314880
    348534214967810805310710269486578893070864
    580518828225463252865019373713229521032314884
    348534214967810805310710269486578893070868
    ⟨2, of_decide_eq_true rfl⟩ cert134 cert169
    (by decide +kernel) cert134Checked cert169Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch161 : Certificate 149 1467 991 :=
  (.split ⟨7, of_decide_eq_true rfl⟩
    (.split ⟨84, of_decide_eq_true rfl⟩
      (.split ⟨87, of_decide_eq_true rfl⟩
        (.split ⟨29, of_decide_eq_true rfl⟩
          (.split ⟨42, of_decide_eq_true rfl⟩
            (.split ⟨120, of_decide_eq_true rfl⟩
              (.split ⟨135, of_decide_eq_true rfl⟩
                (.split ⟨11, of_decide_eq_true rfl⟩
                  (.split ⟨38, of_decide_eq_true rfl⟩
                    (.split ⟨69, of_decide_eq_true rfl⟩
                      (.split ⟨101, of_decide_eq_true rfl⟩
                        (.split ⟨116, of_decide_eq_true rfl⟩
                          (.split ⟨6, of_decide_eq_true rfl⟩
                            (.split ⟨71, of_decide_eq_true rfl⟩
                              (.reject ⟨497, of_decide_eq_true rfl⟩)
                              (.split ⟨96, of_decide_eq_true rfl⟩
                                (.split ⟨124, of_decide_eq_true rfl⟩
                                  (.split ⟨122, of_decide_eq_true rfl⟩
                                    (.split ⟨123, of_decide_eq_true rfl⟩
                                      (.split ⟨17, of_decide_eq_true rfl⟩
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
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨981, of_decide_eq_true rfl⟩)
                                        (.accept ⟨997, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1031, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1047, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.reject ⟨350, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1135, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1143, of_decide_eq_true rfl⟩))))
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
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨982, of_decide_eq_true rfl⟩)
                                        (.accept ⟨998, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1032, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1048, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.reject ⟨350, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1136, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1144, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨131, of_decide_eq_true rfl⟩))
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
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨985, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1001, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1035, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1051, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨632, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨986, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1002, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1036, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1052, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨658, of_decide_eq_true rfl⟩)))
                                    (.reject ⟨655, of_decide_eq_true rfl⟩))
                                  (.reject ⟨647, of_decide_eq_true rfl⟩))
                                (.reject ⟨519, of_decide_eq_true rfl⟩)))
                            (.reject ⟨26, of_decide_eq_true rfl⟩))
                          (.reject ⟨620, of_decide_eq_true rfl⟩))
                        (.reject ⟨542, of_decide_eq_true rfl⟩))
                      (.reject ⟨266, of_decide_eq_true rfl⟩))
                    (.reject ⟨185, of_decide_eq_true rfl⟩))
                  (.reject ⟨47, of_decide_eq_true rfl⟩))
                (.split ⟨123, of_decide_eq_true rfl⟩
                  (.split ⟨38, of_decide_eq_true rfl⟩
                    (.split ⟨17, of_decide_eq_true rfl⟩
                      (.split ⟨96, of_decide_eq_true rfl⟩
                        (.split ⟨69, of_decide_eq_true rfl⟩
                          (.split ⟨11, of_decide_eq_true rfl⟩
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
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨983, of_decide_eq_true rfl⟩)
                                        (.accept ⟨999, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1033, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1049, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.reject ⟨350, of_decide_eq_true rfl⟩)
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1137, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1145, of_decide_eq_true rfl⟩))))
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
                                    (.split ⟨86, of_decide_eq_true rfl⟩
                                      (.accept ⟨984, of_decide_eq_true rfl⟩)
                                      (.accept ⟨1000, of_decide_eq_true rfl⟩))
                                    (.split ⟨86, of_decide_eq_true rfl⟩
                                      (.accept ⟨1034, of_decide_eq_true rfl⟩)
                                      (.accept ⟨1050, of_decide_eq_true rfl⟩)))
                                  (.reject ⟨664, of_decide_eq_true rfl⟩))
                                (.split ⟨141, of_decide_eq_true rfl⟩
                                  (.reject ⟨350, of_decide_eq_true rfl⟩)
                                  (.split ⟨86, of_decide_eq_true rfl⟩
                                    (.accept ⟨1138, of_decide_eq_true rfl⟩)
                                    (.accept ⟨1146, of_decide_eq_true rfl⟩)))))
                            (.split ⟨86, of_decide_eq_true rfl⟩
                              (.split ⟨101, of_decide_eq_true rfl⟩
                                (.reject ⟨46, of_decide_eq_true rfl⟩)
                                (.split ⟨93, of_decide_eq_true rfl⟩
                                  (.reject ⟨143, of_decide_eq_true rfl⟩)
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
                                        (.accept ⟨989, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1039, of_decide_eq_true rfl⟩))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.reject ⟨350, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1139, of_decide_eq_true rfl⟩)))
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
                                        (.accept ⟨990, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1040, of_decide_eq_true rfl⟩))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                      (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.reject ⟨350, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1140, of_decide_eq_true rfl⟩))))))
                              (.reject ⟨39, of_decide_eq_true rfl⟩)))
                          (.split ⟨11, of_decide_eq_true rfl⟩
                            (.reject ⟨266, of_decide_eq_true rfl⟩)
                            (.split ⟨86, of_decide_eq_true rfl⟩
                              (.split ⟨101, of_decide_eq_true rfl⟩
                                (.reject ⟨46, of_decide_eq_true rfl⟩)
                                (.split ⟨93, of_decide_eq_true rfl⟩
                                  (.reject ⟨143, of_decide_eq_true rfl⟩)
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
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨65, of_decide_eq_true rfl⟩
                                        (.split ⟨125, of_decide_eq_true rfl⟩
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.accept ⟨993, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1043, of_decide_eq_true rfl⟩))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.reject ⟨350, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1141, of_decide_eq_true rfl⟩)))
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
                                        (.accept ⟨994, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1044, of_decide_eq_true rfl⟩))
                                        (.reject ⟨664, of_decide_eq_true rfl⟩))
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.reject ⟨350, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1142, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨749, of_decide_eq_true rfl⟩))
                                        (.reject ⟨653, of_decide_eq_true rfl⟩))
                                        (.reject ⟨646, of_decide_eq_true rfl⟩))
                                        (.reject ⟨508, of_decide_eq_true rfl⟩))
                                        (.reject ⟨8, of_decide_eq_true rfl⟩))
                                        (.reject ⟨51, of_decide_eq_true rfl⟩))
                                      (.reject ⟨373, of_decide_eq_true rfl⟩)))))
                              (.reject ⟨39, of_decide_eq_true rfl⟩))))
                        (.reject ⟨511, of_decide_eq_true rfl⟩))
                      (.reject ⟨131, of_decide_eq_true rfl⟩))
                    (.reject ⟨123, of_decide_eq_true rfl⟩))
                  (.split ⟨65, of_decide_eq_true rfl⟩
                    (.split ⟨51, of_decide_eq_true rfl⟩
                      (.reject ⟨660, of_decide_eq_true rfl⟩)
                      (.split ⟨100, of_decide_eq_true rfl⟩
                        (.reject ⟨661, of_decide_eq_true rfl⟩)
                        (.split ⟨125, of_decide_eq_true rfl⟩
                          (.split ⟨69, of_decide_eq_true rfl⟩
                            (.split ⟨11, of_decide_eq_true rfl⟩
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
                                        (.accept ⟨987, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1003, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1037, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1053, of_decide_eq_true rfl⟩)))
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
                                    (.accept ⟨988, of_decide_eq_true rfl⟩)
                                    (.accept ⟨1004, of_decide_eq_true rfl⟩))
                                  (.split ⟨86, of_decide_eq_true rfl⟩
                                    (.accept ⟨1038, of_decide_eq_true rfl⟩)
                                    (.accept ⟨1054, of_decide_eq_true rfl⟩))))
                              (.split ⟨101, of_decide_eq_true rfl⟩
                                (.reject ⟨46, of_decide_eq_true rfl⟩)
                                (.split ⟨86, of_decide_eq_true rfl⟩
                                  (.split ⟨93, of_decide_eq_true rfl⟩
                                    (.reject ⟨143, of_decide_eq_true rfl⟩)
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
                                        (.accept ⟨991, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1041, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨632, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨184, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                      (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.accept ⟨992, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1042, of_decide_eq_true rfl⟩))))
                                  (.reject ⟨48, of_decide_eq_true rfl⟩))))
                            (.split ⟨11, of_decide_eq_true rfl⟩
                              (.reject ⟨266, of_decide_eq_true rfl⟩)
                              (.split ⟨101, of_decide_eq_true rfl⟩
                                (.reject ⟨46, of_decide_eq_true rfl⟩)
                                (.split ⟨86, of_decide_eq_true rfl⟩
                                  (.split ⟨93, of_decide_eq_true rfl⟩
                                    (.reject ⟨143, of_decide_eq_true rfl⟩)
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
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.accept ⟨995, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1045, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨632, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨184, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.accept ⟨996, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1046, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨749, of_decide_eq_true rfl⟩))
                                        (.reject ⟨653, of_decide_eq_true rfl⟩))
                                        (.reject ⟨646, of_decide_eq_true rfl⟩))
                                        (.reject ⟨508, of_decide_eq_true rfl⟩))
                                        (.reject ⟨8, of_decide_eq_true rfl⟩))
                                        (.reject ⟨51, of_decide_eq_true rfl⟩))
                                        (.reject ⟨373, of_decide_eq_true rfl⟩))))
                                  (.reject ⟨48, of_decide_eq_true rfl⟩)))))
                          (.reject ⟨664, of_decide_eq_true rfl⟩))))
                    (.reject ⟨658, of_decide_eq_true rfl⟩))))
              (.reject ⟨642, of_decide_eq_true rfl⟩))
            (.reject ⟨220, of_decide_eq_true rfl⟩))
          (.reject ⟨153, of_decide_eq_true rfl⟩))
        (.reject ⟨138, of_decide_eq_true rfl⟩))
      (.reject ⟨133, of_decide_eq_true rfl⟩))
    (.reject ⟨28, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch161Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    100810778298524642949876563813198178045403696
    certificateBranch161 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch162 : Certificate 149 1467 991 :=
  (.split ⟨7, of_decide_eq_true rfl⟩
    (.reject ⟨354, of_decide_eq_true rfl⟩)
    (.split ⟨17, of_decide_eq_true rfl⟩
      (.split ⟨11, of_decide_eq_true rfl⟩
        (.split ⟨38, of_decide_eq_true rfl⟩
          (.split ⟨69, of_decide_eq_true rfl⟩
            (.split ⟨135, of_decide_eq_true rfl⟩
              (.split ⟨101, of_decide_eq_true rfl⟩
                (.split ⟨116, of_decide_eq_true rfl⟩
                  (.split ⟨6, of_decide_eq_true rfl⟩
                    (.split ⟨71, of_decide_eq_true rfl⟩
                      (.reject ⟨497, of_decide_eq_true rfl⟩)
                      (.split ⟨96, of_decide_eq_true rfl⟩
                        (.split ⟨87, of_decide_eq_true rfl⟩
                          (.split ⟨42, of_decide_eq_true rfl⟩
                            (.split ⟨84, of_decide_eq_true rfl⟩
                              (.split ⟨65, of_decide_eq_true rfl⟩
                                (.split ⟨125, of_decide_eq_true rfl⟩
                                  (.split ⟨40, of_decide_eq_true rfl⟩
                                    (.split ⟨41, of_decide_eq_true rfl⟩
                                      (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨123, of_decide_eq_true rfl⟩
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1005, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1009, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1055, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1059, of_decide_eq_true rfl⟩)))
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.reject ⟨660, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.reject ⟨661, of_decide_eq_true rfl⟩)
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1007, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1011, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1057, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1061, of_decide_eq_true rfl⟩))))))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨632, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                      (.reject ⟨199, of_decide_eq_true rfl⟩))
                                    (.split ⟨123, of_decide_eq_true rfl⟩
                                      (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1006, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1010, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1056, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1060, of_decide_eq_true rfl⟩)))
                                      (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.reject ⟨660, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.reject ⟨661, of_decide_eq_true rfl⟩)
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1008, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1012, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1058, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1062, of_decide_eq_true rfl⟩)))))))
                                  (.reject ⟨664, of_decide_eq_true rfl⟩))
                                (.split ⟨141, of_decide_eq_true rfl⟩
                                  (.reject ⟨350, of_decide_eq_true rfl⟩)
                                  (.split ⟨123, of_decide_eq_true rfl⟩
                                    (.split ⟨40, of_decide_eq_true rfl⟩
                                      (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1147, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1149, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨632, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                      (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨1148, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1150, of_decide_eq_true rfl⟩)))
                                    (.reject ⟨658, of_decide_eq_true rfl⟩))))
                              (.reject ⟨439, of_decide_eq_true rfl⟩))
                            (.reject ⟨226, of_decide_eq_true rfl⟩))
                          (.split ⟨84, of_decide_eq_true rfl⟩
                            (.reject ⟨353, of_decide_eq_true rfl⟩)
                            (.split ⟨86, of_decide_eq_true rfl⟩
                              (.reject ⟨455, of_decide_eq_true rfl⟩)
                              (.split ⟨65, of_decide_eq_true rfl⟩
                                (.split ⟨125, of_decide_eq_true rfl⟩
                                  (.split ⟨40, of_decide_eq_true rfl⟩
                                    (.split ⟨41, of_decide_eq_true rfl⟩
                                      (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨117, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨123, of_decide_eq_true rfl⟩
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.accept ⟨1013, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1063, of_decide_eq_true rfl⟩))
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.reject ⟨660, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.reject ⟨661, of_decide_eq_true rfl⟩)
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.accept ⟨1015, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1065, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨632, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                      (.reject ⟨199, of_decide_eq_true rfl⟩))
                                    (.split ⟨123, of_decide_eq_true rfl⟩
                                      (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.accept ⟨1014, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1064, of_decide_eq_true rfl⟩))
                                      (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.reject ⟨660, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.reject ⟨661, of_decide_eq_true rfl⟩)
                                        (.split ⟨141, of_decide_eq_true rfl⟩
                                        (.accept ⟨1016, of_decide_eq_true rfl⟩)
                                        (.accept ⟨1066, of_decide_eq_true rfl⟩))))))
                                  (.reject ⟨664, of_decide_eq_true rfl⟩))
                                (.split ⟨141, of_decide_eq_true rfl⟩
                                  (.reject ⟨350, of_decide_eq_true rfl⟩)
                                  (.split ⟨123, of_decide_eq_true rfl⟩
                                    (.split ⟨40, of_decide_eq_true rfl⟩
                                      (.accept ⟨1151, of_decide_eq_true rfl⟩)
                                      (.accept ⟨1152, of_decide_eq_true rfl⟩))
                                    (.reject ⟨658, of_decide_eq_true rfl⟩)))))))
                        (.reject ⟨519, of_decide_eq_true rfl⟩)))
                    (.reject ⟨26, of_decide_eq_true rfl⟩))
                  (.reject ⟨620, of_decide_eq_true rfl⟩))
                (.reject ⟨542, of_decide_eq_true rfl⟩))
              (.reject ⟨730, of_decide_eq_true rfl⟩))
            (.reject ⟨266, of_decide_eq_true rfl⟩))
          (.reject ⟨164, of_decide_eq_true rfl⟩))
        (.reject ⟨36, of_decide_eq_true rfl⟩))
      (.reject ⟨29, of_decide_eq_true rfl⟩)))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch162Checked : Certificate.checkMask projection candidates clauses
    580518828225463569777669430770579895342333952
    100810778298524326037226506755847803869602352
    certificateBranch162 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch160 : Certificate 149 1467 991 :=
  .split ⟨98, of_decide_eq_true rfl⟩ certificateBranch161
    certificateBranch162

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch160Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    100810778298524326037226506755847803869602352
    certificateBranch160 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    100810778298524326037226506755847803869602352
    580518828225463569777669430770579895342333952
    100810778298524642949876563813198178045403696
    ⟨98, of_decide_eq_true rfl⟩ certificateBranch161 certificateBranch162
    (by decide +kernel) certificateBranch161Checked certificateBranch162Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch163 : Certificate 149 1467 991 :=
  (.reject ⟨649, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch163Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229522240274432
    100810778298524326037226506755847802795860528
    certificateBranch163 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch159 : Certificate 149 1467 991 :=
  .split ⟨30, of_decide_eq_true rfl⟩ certificateBranch160
    certificateBranch163

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch159Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    100810778298524326037226506755847802795860528
    certificateBranch159 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    100810778298524326037226506755847802795860528
    580518828225463252865019373713229522240274432
    100810778298524326037226506755847803869602352
    ⟨30, of_decide_eq_true rfl⟩ certificateBranch160 certificateBranch163
    (by decide +kernel) certificateBranch160Checked certificateBranch163Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch164 : Certificate 149 1467 991 :=
  (.reject ⟨636, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch164Checked : Certificate.checkMask projection candidates clauses
    580518828557770251811248341939181286236618752
    100810777966217327090997538529896037725774384
    certificateBranch164 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch158 : Certificate 149 1467 991 :=
  .split ⟨118, of_decide_eq_true rfl⟩ certificateBranch159
    certificateBranch164

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch158Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    100810777966217327090997538529896037725774384
    certificateBranch158 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    100810777966217327090997538529896037725774384
    580518828557770251811248341939181286236618752
    100810778298524326037226506755847802795860528
    ⟨118, of_decide_eq_true rfl⟩ certificateBranch159 certificateBranch164
    (by decide +kernel) certificateBranch159Checked certificateBranch164Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch165 : Certificate 149 1467 991 :=
  (.reject ⟨456, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch165Checked : Certificate.checkMask projection candidates clauses
    580518828225463253174504383534574589891313664
    100810777966217326781512528708550969000993328
    certificateBranch165 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch157 : Certificate 149 1467 991 :=
  .split ⟨88, of_decide_eq_true rfl⟩ certificateBranch158
    certificateBranch165

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch157Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    100810777966217326781512528708550969000993328
    certificateBranch157 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    100810777966217326781512528708550969000993328
    580518828225463253174504383534574589891313664
    100810777966217327090997538529896037725774384
    ⟨88, of_decide_eq_true rfl⟩ certificateBranch158 certificateBranch165
    (by decide +kernel) certificateBranch158Checked certificateBranch165Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch166 : Certificate 149 1467 991 :=
  (.reject ⟨443, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch166Checked : Certificate.checkMask projection candidates clauses
    580518828225463252903704999940897654757130240
    100810777966217326742826902480882835410395696
    certificateBranch166 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch156 : Certificate 149 1467 991 :=
  .split ⟨85, of_decide_eq_true rfl⟩ certificateBranch157
    certificateBranch166

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch156Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    100810777966217326742826902480882835410395696
    certificateBranch156 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    100810777966217326742826902480882835410395696
    580518828225463252903704999940897654757130240
    100810777966217326781512528708550969000993328
    ⟨85, of_decide_eq_true rfl⟩ certificateBranch157 certificateBranch166
    (by decide +kernel) certificateBranch157Checked certificateBranch166Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch167 : Certificate 149 1467 991 :=
  (.reject ⟨722, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch167Checked : Certificate.checkMask projection candidates clauses
    591669200824728564435787232849553701919522816
    89660405366952015172059043344558654657405488
    certificateBranch167 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch155 : Certificate 149 1467 991 :=
  .split ⟨143, of_decide_eq_true rfl⟩ certificateBranch156
    certificateBranch167

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch155Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366952015172059043344558654657405488
    certificateBranch155 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366952015172059043344558654657405488
    591669200824728564435787232849553701919522816
    100810777966217326742826902480882835410395696
    ⟨143, of_decide_eq_true rfl⟩ certificateBranch156 certificateBranch167
    (by decide +kernel) certificateBranch156Checked certificateBranch167Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch168 : Certificate 149 1467 991 :=
  (.reject ⟨549, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch168Checked : Certificate.checkMask projection candidates clauses
    580518828225503817684226677054077415669104640
    89660405366911450352851740003710760154833456
    certificateBranch168 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch154 : Certificate 149 1467 991 :=
  .split ⟨105, of_decide_eq_true rfl⟩ certificateBranch155
    certificateBranch168

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch154Checked : Certificate.checkMask projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366911450352851740003710760154833456
    certificateBranch154 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    580518828225463252865019373713229521166532608
    89660405366911450352851740003710760154833456
    580518828225503817684226677054077415669104640
    89660405366952015172059043344558654657405488
    ⟨105, of_decide_eq_true rfl⟩ certificateBranch155 certificateBranch168
    (by decide +kernel) certificateBranch155Checked certificateBranch168Checked

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
