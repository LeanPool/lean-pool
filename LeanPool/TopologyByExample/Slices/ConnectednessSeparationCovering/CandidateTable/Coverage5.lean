/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.CandidateTable.Coverage4

/-! # Coverage certificate for the topology profiles -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch94 : Certificate 149 1467 991 :=
  (.split ⟨2, of_decide_eq_true rfl⟩
    (.split ⟨11, of_decide_eq_true rfl⟩
      (.split ⟨29, of_decide_eq_true rfl⟩
        (.split ⟨69, of_decide_eq_true rfl⟩
          (.split ⟨61, of_decide_eq_true rfl⟩
            (.split ⟨98, of_decide_eq_true rfl⟩
              (.split ⟨7, of_decide_eq_true rfl⟩
                (.split ⟨104, of_decide_eq_true rfl⟩
                  (.split ⟨120, of_decide_eq_true rfl⟩
                    (.split ⟨122, of_decide_eq_true rfl⟩
                      (.split ⟨123, of_decide_eq_true rfl⟩
                        (.split ⟨78, of_decide_eq_true rfl⟩
                          (.split ⟨108, of_decide_eq_true rfl⟩
                            (.split ⟨52, of_decide_eq_true rfl⟩
                              (.split ⟨134, of_decide_eq_true rfl⟩
                                (.split ⟨135, of_decide_eq_true rfl⟩
                                  (.split ⟨38, of_decide_eq_true rfl⟩
                                    (.split ⟨101, of_decide_eq_true rfl⟩
                                      (.split ⟨116, of_decide_eq_true rfl⟩
                                        (.split ⟨6, of_decide_eq_true rfl⟩
                                        (.split ⟨71, of_decide_eq_true rfl⟩
                                        (.reject ⟨497, of_decide_eq_true rfl⟩)
                                        (.split ⟨96, of_decide_eq_true rfl⟩
                                        (.split ⟨97, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨820, of_decide_eq_true rfl⟩)
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨836, of_decide_eq_true rfl⟩)
                                        (.accept ⟨844, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.reject ⟨439, of_decide_eq_true rfl⟩)
                                        (.accept ⟨848, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨821, of_decide_eq_true rfl⟩)
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨837, of_decide_eq_true rfl⟩)
                                        (.accept ⟨845, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.reject ⟨439, of_decide_eq_true rfl⟩)
                                        (.accept ⟨849, of_decide_eq_true rfl⟩)))))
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
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨822, of_decide_eq_true rfl⟩)
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨838, of_decide_eq_true rfl⟩)
                                        (.accept ⟨846, of_decide_eq_true rfl⟩))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.reject ⟨439, of_decide_eq_true rfl⟩)
                                        (.accept ⟨850, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨523, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨519, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨26, of_decide_eq_true rfl⟩))
                                        (.reject ⟨620, of_decide_eq_true rfl⟩))
                                      (.reject ⟨542, of_decide_eq_true rfl⟩))
                                    (.reject ⟨185, of_decide_eq_true rfl⟩))
                                  (.split ⟨48, of_decide_eq_true rfl⟩
                                    (.split ⟨87, of_decide_eq_true rfl⟩
                                      (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨97, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨824, of_decide_eq_true rfl⟩)
                                        (.accept ⟨840, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨184, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨825, of_decide_eq_true rfl⟩)
                                        (.accept ⟨841, of_decide_eq_true rfl⟩)))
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
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨826, of_decide_eq_true rfl⟩)
                                        (.accept ⟨842, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨523, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                      (.reject ⟨729, of_decide_eq_true rfl⟩))
                                    (.reject ⟨298, of_decide_eq_true rfl⟩)))
                                (.split ⟨86, of_decide_eq_true rfl⟩
                                  (.split ⟨87, of_decide_eq_true rfl⟩
                                    (.split ⟨84, of_decide_eq_true rfl⟩
                                      (.split ⟨68, of_decide_eq_true rfl⟩
                                        (.reject ⟨723, of_decide_eq_true rfl⟩)
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.reject ⟨725, of_decide_eq_true rfl⟩)
                                        (.split ⟨48, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.reject ⟨542, of_decide_eq_true rfl⟩)
                                        (.split ⟨97, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨828, of_decide_eq_true rfl⟩)
                                        (.accept ⟨829, of_decide_eq_true rfl⟩))
                                        (.reject ⟨366, of_decide_eq_true rfl⟩))
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨524, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.accept ⟨830, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨523, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨297, of_decide_eq_true rfl⟩))))
                                      (.reject ⟨439, of_decide_eq_true rfl⟩))
                                    (.reject ⟨455, of_decide_eq_true rfl⟩))
                                  (.reject ⟨450, of_decide_eq_true rfl⟩)))
                              (.reject ⟨307, of_decide_eq_true rfl⟩))
                            (.split ⟨77, of_decide_eq_true rfl⟩
                              (.split ⟨12, of_decide_eq_true rfl⟩
                                (.split ⟨84, of_decide_eq_true rfl⟩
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
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨107, of_decide_eq_true rfl⟩
                                        (.split ⟨68, of_decide_eq_true rfl⟩
                                        (.reject ⟨723, of_decide_eq_true rfl⟩)
                                        (.split ⟨101, of_decide_eq_true rfl⟩
                                        (.reject ⟨725, of_decide_eq_true rfl⟩)
                                        (.split ⟨48, of_decide_eq_true rfl⟩
                                        (.split ⟨135, of_decide_eq_true rfl⟩
                                        (.reject ⟨542, of_decide_eq_true rfl⟩)
                                        (.split ⟨140, of_decide_eq_true rfl⟩
                                        (.split ⟨97, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨832, of_decide_eq_true rfl⟩)
                                        (.accept ⟨833, of_decide_eq_true rfl⟩))
                                        (.reject ⟨366, of_decide_eq_true rfl⟩))
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨524, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.accept ⟨834, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨523, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨749, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨297, of_decide_eq_true rfl⟩))))
                                        (.reject ⟨589, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.reject ⟨450, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨352, of_decide_eq_true rfl⟩)))))
                                  (.reject ⟨441, of_decide_eq_true rfl⟩))
                                (.reject ⟨51, of_decide_eq_true rfl⟩))
                              (.reject ⟨379, of_decide_eq_true rfl⟩)))
                          (.reject ⟨384, of_decide_eq_true rfl⟩))
                        (.reject ⟨659, of_decide_eq_true rfl⟩))
                      (.reject ⟨654, of_decide_eq_true rfl⟩))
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
theorem certificateBranch94Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    92427624109724274863945418693687097417540152
    certificateBranch94 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch101 : Certificate 149 1467 991 :=
  (.split ⟨7, of_decide_eq_true rfl⟩
    (.split ⟨87, of_decide_eq_true rfl⟩
      (.split ⟨29, of_decide_eq_true rfl⟩
        (.split ⟨84, of_decide_eq_true rfl⟩
          (.split ⟨120, of_decide_eq_true rfl⟩
            (.split ⟨69, of_decide_eq_true rfl⟩
              (.split ⟨123, of_decide_eq_true rfl⟩
                (.split ⟨38, of_decide_eq_true rfl⟩
                  (.split ⟨17, of_decide_eq_true rfl⟩
                    (.split ⟨78, of_decide_eq_true rfl⟩
                      (.split ⟨50, of_decide_eq_true rfl⟩
                        (.split ⟨96, of_decide_eq_true rfl⟩
                          (.split ⟨135, of_decide_eq_true rfl⟩
                            (.split ⟨101, of_decide_eq_true rfl⟩
                              (.split ⟨116, of_decide_eq_true rfl⟩
                                (.split ⟨6, of_decide_eq_true rfl⟩
                                  (.split ⟨71, of_decide_eq_true rfl⟩
                                    (.reject ⟨497, of_decide_eq_true rfl⟩)
                                    (.split ⟨124, of_decide_eq_true rfl⟩
                                      (.split ⟨122, of_decide_eq_true rfl⟩
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.split ⟨97, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨852, of_decide_eq_true rfl⟩)
                                        (.accept ⟨884, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨853, of_decide_eq_true rfl⟩)
                                        (.accept ⟨885, of_decide_eq_true rfl⟩)))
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
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨854, of_decide_eq_true rfl⟩)
                                        (.accept ⟨886, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨523, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨705, of_decide_eq_true rfl⟩))
                                        (.reject ⟨655, of_decide_eq_true rfl⟩))
                                      (.reject ⟨647, of_decide_eq_true rfl⟩)))
                                  (.reject ⟨26, of_decide_eq_true rfl⟩))
                                (.reject ⟨620, of_decide_eq_true rfl⟩))
                              (.reject ⟨542, of_decide_eq_true rfl⟩))
                            (.split ⟨97, of_decide_eq_true rfl⟩
                              (.split ⟨74, of_decide_eq_true rfl⟩
                                (.split ⟨40, of_decide_eq_true rfl⟩
                                  (.split ⟨41, of_decide_eq_true rfl⟩
                                    (.split ⟨39, of_decide_eq_true rfl⟩
                                      (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.accept ⟨856, of_decide_eq_true rfl⟩)
                                        (.accept ⟨868, of_decide_eq_true rfl⟩))
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.accept ⟨888, of_decide_eq_true rfl⟩)
                                        (.reject ⟨39, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                      (.reject ⟨192, of_decide_eq_true rfl⟩))
                                    (.reject ⟨199, of_decide_eq_true rfl⟩))
                                  (.split ⟨86, of_decide_eq_true rfl⟩
                                    (.split ⟨11, of_decide_eq_true rfl⟩
                                      (.accept ⟨857, of_decide_eq_true rfl⟩)
                                      (.accept ⟨869, of_decide_eq_true rfl⟩))
                                    (.split ⟨11, of_decide_eq_true rfl⟩
                                      (.accept ⟨889, of_decide_eq_true rfl⟩)
                                      (.reject ⟨39, of_decide_eq_true rfl⟩))))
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
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.accept ⟨858, of_decide_eq_true rfl⟩)
                                        (.accept ⟨870, of_decide_eq_true rfl⟩))
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.accept ⟨890, of_decide_eq_true rfl⟩)
                                        (.reject ⟨39, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩)))))
                                  (.reject ⟨506, of_decide_eq_true rfl⟩))
                                (.reject ⟨523, of_decide_eq_true rfl⟩))))
                          (.reject ⟨511, of_decide_eq_true rfl⟩))
                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                      (.reject ⟨384, of_decide_eq_true rfl⟩))
                    (.reject ⟨131, of_decide_eq_true rfl⟩))
                  (.reject ⟨123, of_decide_eq_true rfl⟩))
                (.split ⟨51, of_decide_eq_true rfl⟩
                  (.reject ⟨660, of_decide_eq_true rfl⟩)
                  (.split ⟨100, of_decide_eq_true rfl⟩
                    (.reject ⟨661, of_decide_eq_true rfl⟩)
                    (.split ⟨135, of_decide_eq_true rfl⟩
                      (.split ⟨38, of_decide_eq_true rfl⟩
                        (.split ⟨101, of_decide_eq_true rfl⟩
                          (.split ⟨116, of_decide_eq_true rfl⟩
                            (.split ⟨6, of_decide_eq_true rfl⟩
                              (.split ⟨71, of_decide_eq_true rfl⟩
                                (.reject ⟨497, of_decide_eq_true rfl⟩)
                                (.split ⟨96, of_decide_eq_true rfl⟩
                                  (.split ⟨124, of_decide_eq_true rfl⟩
                                    (.split ⟨122, of_decide_eq_true rfl⟩
                                      (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.split ⟨97, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨860, of_decide_eq_true rfl⟩)
                                        (.accept ⟨892, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                        (.reject ⟨192, of_decide_eq_true rfl⟩))
                                        (.reject ⟨199, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨861, of_decide_eq_true rfl⟩)
                                        (.accept ⟨893, of_decide_eq_true rfl⟩)))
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
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨862, of_decide_eq_true rfl⟩)
                                        (.accept ⟨894, of_decide_eq_true rfl⟩))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨198, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨523, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨705, of_decide_eq_true rfl⟩))
                                      (.reject ⟨655, of_decide_eq_true rfl⟩))
                                    (.reject ⟨647, of_decide_eq_true rfl⟩))
                                  (.reject ⟨519, of_decide_eq_true rfl⟩)))
                              (.reject ⟨26, of_decide_eq_true rfl⟩))
                            (.reject ⟨620, of_decide_eq_true rfl⟩))
                          (.reject ⟨542, of_decide_eq_true rfl⟩))
                        (.reject ⟨185, of_decide_eq_true rfl⟩))
                      (.split ⟨97, of_decide_eq_true rfl⟩
                        (.split ⟨74, of_decide_eq_true rfl⟩
                          (.split ⟨40, of_decide_eq_true rfl⟩
                            (.split ⟨41, of_decide_eq_true rfl⟩
                              (.split ⟨39, of_decide_eq_true rfl⟩
                                (.split ⟨89, of_decide_eq_true rfl⟩
                                  (.split ⟨38, of_decide_eq_true rfl⟩
                                    (.split ⟨94, of_decide_eq_true rfl⟩
                                      (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.accept ⟨864, of_decide_eq_true rfl⟩)
                                        (.accept ⟨872, of_decide_eq_true rfl⟩))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨510, of_decide_eq_true rfl⟩))
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.accept ⟨896, of_decide_eq_true rfl⟩)
                                        (.accept ⟨900, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                      (.reject ⟨506, of_decide_eq_true rfl⟩))
                                    (.reject ⟨184, of_decide_eq_true rfl⟩))
                                  (.reject ⟨459, of_decide_eq_true rfl⟩))
                                (.reject ⟨192, of_decide_eq_true rfl⟩))
                              (.reject ⟨199, of_decide_eq_true rfl⟩))
                            (.split ⟨86, of_decide_eq_true rfl⟩
                              (.split ⟨78, of_decide_eq_true rfl⟩
                                (.split ⟨50, of_decide_eq_true rfl⟩
                                  (.split ⟨11, of_decide_eq_true rfl⟩
                                    (.accept ⟨865, of_decide_eq_true rfl⟩)
                                    (.accept ⟨873, of_decide_eq_true rfl⟩))
                                  (.reject ⟨300, of_decide_eq_true rfl⟩))
                                (.reject ⟨510, of_decide_eq_true rfl⟩))
                              (.split ⟨11, of_decide_eq_true rfl⟩
                                (.accept ⟨897, of_decide_eq_true rfl⟩)
                                (.accept ⟨901, of_decide_eq_true rfl⟩))))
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
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.accept ⟨866, of_decide_eq_true rfl⟩)
                                        (.accept ⟨874, of_decide_eq_true rfl⟩))
                                        (.split ⟨11, of_decide_eq_true rfl⟩
                                        (.accept ⟨898, of_decide_eq_true rfl⟩)
                                        (.reject ⟨713, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩)))
                                    (.reject ⟨300, of_decide_eq_true rfl⟩)))
                                (.reject ⟨198, of_decide_eq_true rfl⟩)))
                            (.reject ⟨506, of_decide_eq_true rfl⟩))
                          (.reject ⟨523, of_decide_eq_true rfl⟩)))))))
              (.split ⟨11, of_decide_eq_true rfl⟩
                (.reject ⟨266, of_decide_eq_true rfl⟩)
                (.split ⟨68, of_decide_eq_true rfl⟩
                  (.reject ⟨267, of_decide_eq_true rfl⟩)
                  (.split ⟨86, of_decide_eq_true rfl⟩
                    (.split ⟨77, of_decide_eq_true rfl⟩
                      (.split ⟨12, of_decide_eq_true rfl⟩
                        (.split ⟨95, of_decide_eq_true rfl⟩
                          (.split ⟨78, of_decide_eq_true rfl⟩
                            (.split ⟨50, of_decide_eq_true rfl⟩
                              (.split ⟨124, of_decide_eq_true rfl⟩
                                (.split ⟨122, of_decide_eq_true rfl⟩
                                  (.split ⟨135, of_decide_eq_true rfl⟩
                                    (.reject ⟨705, of_decide_eq_true rfl⟩)
                                    (.split ⟨140, of_decide_eq_true rfl⟩
                                      (.split ⟨123, of_decide_eq_true rfl⟩
                                        (.split ⟨38, of_decide_eq_true rfl⟩
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨96, of_decide_eq_true rfl⟩
                                        (.split ⟨97, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨876, of_decide_eq_true rfl⟩)
                                        (.accept ⟨877, of_decide_eq_true rfl⟩))
                                        (.reject ⟨366, of_decide_eq_true rfl⟩))
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨524, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.accept ⟨878, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨523, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨511, of_decide_eq_true rfl⟩))
                                        (.reject ⟨131, of_decide_eq_true rfl⟩))
                                        (.reject ⟨123, of_decide_eq_true rfl⟩))
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.reject ⟨660, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.reject ⟨661, of_decide_eq_true rfl⟩)
                                        (.split ⟨97, of_decide_eq_true rfl⟩
                                        (.split ⟨74, of_decide_eq_true rfl⟩
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.accept ⟨880, of_decide_eq_true rfl⟩)
                                        (.accept ⟨881, of_decide_eq_true rfl⟩))
                                        (.reject ⟨366, of_decide_eq_true rfl⟩))
                                        (.split ⟨39, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨41, of_decide_eq_true rfl⟩
                                        (.reject ⟨524, of_decide_eq_true rfl⟩)
                                        (.split ⟨40, of_decide_eq_true rfl⟩
                                        (.reject ⟨199, of_decide_eq_true rfl⟩)
                                        (.accept ⟨882, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨523, of_decide_eq_true rfl⟩))))))
                                      (.reject ⟨749, of_decide_eq_true rfl⟩)))
                                  (.reject ⟨653, of_decide_eq_true rfl⟩))
                                (.reject ⟨646, of_decide_eq_true rfl⟩))
                              (.reject ⟨300, of_decide_eq_true rfl⟩))
                            (.reject ⟨510, of_decide_eq_true rfl⟩))
                          (.reject ⟨508, of_decide_eq_true rfl⟩))
                        (.reject ⟨51, of_decide_eq_true rfl⟩))
                      (.reject ⟨373, of_decide_eq_true rfl⟩))
                    (.reject ⟨268, of_decide_eq_true rfl⟩)))))
            (.reject ⟨642, of_decide_eq_true rfl⟩))
          (.reject ⟨439, of_decide_eq_true rfl⟩))
        (.reject ⟨153, of_decide_eq_true rfl⟩))
      (.reject ⟨138, of_decide_eq_true rfl⟩))
    (.reject ⟨28, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch101Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254060048744448
    92449402181532050391916739049102052660617784
    certificateBranch101 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch102 : Certificate 149 1467 991 :=
  (.split ⟨135, of_decide_eq_true rfl⟩
    (.split ⟨38, of_decide_eq_true rfl⟩
      (.split ⟨101, of_decide_eq_true rfl⟩
        (.split ⟨116, of_decide_eq_true rfl⟩
          (.split ⟨6, of_decide_eq_true rfl⟩
            (.split ⟨71, of_decide_eq_true rfl⟩
              (.reject ⟨497, of_decide_eq_true rfl⟩)
              (.split ⟨96, of_decide_eq_true rfl⟩
                (.split ⟨11, of_decide_eq_true rfl⟩
                  (.split ⟨69, of_decide_eq_true rfl⟩
                    (.split ⟨97, of_decide_eq_true rfl⟩
                      (.split ⟨74, of_decide_eq_true rfl⟩
                        (.split ⟨123, of_decide_eq_true rfl⟩
                          (.split ⟨17, of_decide_eq_true rfl⟩
                            (.split ⟨78, of_decide_eq_true rfl⟩
                              (.split ⟨50, of_decide_eq_true rfl⟩
                                (.split ⟨40, of_decide_eq_true rfl⟩
                                  (.split ⟨41, of_decide_eq_true rfl⟩
                                    (.split ⟨39, of_decide_eq_true rfl⟩
                                      (.split ⟨89, of_decide_eq_true rfl⟩
                                        (.split ⟨94, of_decide_eq_true rfl⟩
                                        (.split ⟨115, of_decide_eq_true rfl⟩
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨903, of_decide_eq_true rfl⟩)
                                        (.accept ⟨911, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨935, of_decide_eq_true rfl⟩)
                                        (.accept ⟨943, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨919, of_decide_eq_true rfl⟩)
                                        (.accept ⟨927, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨951, of_decide_eq_true rfl⟩)
                                        (.accept ⟨959, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                        (.reject ⟨459, of_decide_eq_true rfl⟩))
                                      (.reject ⟨192, of_decide_eq_true rfl⟩))
                                    (.reject ⟨199, of_decide_eq_true rfl⟩))
                                  (.split ⟨87, of_decide_eq_true rfl⟩
                                    (.split ⟨84, of_decide_eq_true rfl⟩
                                      (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨904, of_decide_eq_true rfl⟩)
                                        (.accept ⟨912, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨936, of_decide_eq_true rfl⟩)
                                        (.accept ⟨944, of_decide_eq_true rfl⟩)))
                                      (.reject ⟨439, of_decide_eq_true rfl⟩))
                                    (.split ⟨86, of_decide_eq_true rfl⟩
                                      (.reject ⟨455, of_decide_eq_true rfl⟩)
                                      (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨920, of_decide_eq_true rfl⟩)
                                        (.accept ⟨928, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨952, of_decide_eq_true rfl⟩)
                                        (.accept ⟨960, of_decide_eq_true rfl⟩))))))
                                (.reject ⟨300, of_decide_eq_true rfl⟩))
                              (.reject ⟨384, of_decide_eq_true rfl⟩))
                            (.reject ⟨131, of_decide_eq_true rfl⟩))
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
                                        (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.accept ⟨907, of_decide_eq_true rfl⟩)
                                        (.accept ⟨939, of_decide_eq_true rfl⟩))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨510, of_decide_eq_true rfl⟩))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.reject ⟨455, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨915, of_decide_eq_true rfl⟩)
                                        (.accept ⟨923, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨947, of_decide_eq_true rfl⟩)
                                        (.accept ⟨955, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.reject ⟨439, of_decide_eq_true rfl⟩)
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.accept ⟨931, of_decide_eq_true rfl⟩)
                                        (.accept ⟨963, of_decide_eq_true rfl⟩))
                                        (.reject ⟨440, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                        (.reject ⟨616, of_decide_eq_true rfl⟩))
                                        (.reject ⟨506, of_decide_eq_true rfl⟩))
                                      (.reject ⟨459, of_decide_eq_true rfl⟩))
                                    (.reject ⟨192, of_decide_eq_true rfl⟩))
                                  (.reject ⟨199, of_decide_eq_true rfl⟩))
                                (.split ⟨86, of_decide_eq_true rfl⟩
                                  (.split ⟨87, of_decide_eq_true rfl⟩
                                    (.split ⟨84, of_decide_eq_true rfl⟩
                                      (.split ⟨78, of_decide_eq_true rfl⟩
                                        (.split ⟨50, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.accept ⟨908, of_decide_eq_true rfl⟩)
                                        (.accept ⟨940, of_decide_eq_true rfl⟩))
                                        (.reject ⟨300, of_decide_eq_true rfl⟩))
                                        (.reject ⟨510, of_decide_eq_true rfl⟩))
                                      (.reject ⟨439, of_decide_eq_true rfl⟩))
                                    (.reject ⟨455, of_decide_eq_true rfl⟩))
                                  (.split ⟨84, of_decide_eq_true rfl⟩
                                    (.split ⟨7, of_decide_eq_true rfl⟩
                                      (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨916, of_decide_eq_true rfl⟩)
                                        (.accept ⟨924, of_decide_eq_true rfl⟩))
                                      (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.accept ⟨948, of_decide_eq_true rfl⟩)
                                        (.accept ⟨956, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                    (.split ⟨87, of_decide_eq_true rfl⟩
                                      (.reject ⟨439, of_decide_eq_true rfl⟩)
                                      (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.accept ⟨932, of_decide_eq_true rfl⟩)
                                        (.accept ⟨964, of_decide_eq_true rfl⟩))
                                        (.reject ⟨440, of_decide_eq_true rfl⟩)))))))))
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
                                      (.split ⟨81, of_decide_eq_true rfl⟩
                                        (.split ⟨123, of_decide_eq_true rfl⟩
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨905, of_decide_eq_true rfl⟩)
                                        (.accept ⟨913, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨937, of_decide_eq_true rfl⟩)
                                        (.accept ⟨945, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨921, of_decide_eq_true rfl⟩)
                                        (.accept ⟨929, of_decide_eq_true rfl⟩))
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨953, of_decide_eq_true rfl⟩)
                                        (.accept ⟨961, of_decide_eq_true rfl⟩)))))
                                        (.reject ⟨131, of_decide_eq_true rfl⟩))
                                        (.split ⟨51, of_decide_eq_true rfl⟩
                                        (.reject ⟨660, of_decide_eq_true rfl⟩)
                                        (.split ⟨100, of_decide_eq_true rfl⟩
                                        (.reject ⟨661, of_decide_eq_true rfl⟩)
                                        (.split ⟨87, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨909, of_decide_eq_true rfl⟩)
                                        (.accept ⟨917, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.accept ⟨941, of_decide_eq_true rfl⟩)
                                        (.accept ⟨949, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩)))
                                        (.reject ⟨439, of_decide_eq_true rfl⟩))
                                        (.split ⟨86, of_decide_eq_true rfl⟩
                                        (.reject ⟨455, of_decide_eq_true rfl⟩)
                                        (.split ⟨7, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨925, of_decide_eq_true rfl⟩)
                                        (.accept ⟨933, of_decide_eq_true rfl⟩))
                                        (.split ⟨17, of_decide_eq_true rfl⟩
                                        (.split ⟨84, of_decide_eq_true rfl⟩
                                        (.accept ⟨957, of_decide_eq_true rfl⟩)
                                        (.accept ⟨965, of_decide_eq_true rfl⟩))
                                        (.reject ⟨29, of_decide_eq_true rfl⟩))))))))
                                        (.reject ⟨712, of_decide_eq_true rfl⟩))
                                      (.reject ⟨616, of_decide_eq_true rfl⟩)))
                                  (.reject ⟨300, of_decide_eq_true rfl⟩)))
                              (.reject ⟨198, of_decide_eq_true rfl⟩)))
                          (.reject ⟨506, of_decide_eq_true rfl⟩))
                        (.reject ⟨523, of_decide_eq_true rfl⟩)))
                    (.reject ⟨266, of_decide_eq_true rfl⟩))
                  (.reject ⟨705, of_decide_eq_true rfl⟩))
                (.reject ⟨519, of_decide_eq_true rfl⟩)))
            (.reject ⟨26, of_decide_eq_true rfl⟩))
          (.reject ⟨620, of_decide_eq_true rfl⟩))
        (.reject ⟨542, of_decide_eq_true rfl⟩))
      (.reject ⟨185, of_decide_eq_true rfl⟩))
    (.reject ⟨730, of_decide_eq_true rfl⟩))

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch102Checked : Certificate.checkMask projection candidates clauses
    535219075753024566196530477903604434224545792
    92449402181531733479266681991751678484816440
    certificateBranch102 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch100 : Certificate 149 1467 991 :=
  .split ⟨98, of_decide_eq_true rfl⟩ certificateBranch101
    certificateBranch102

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch100Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254060048744448
    92449402181531733479266681991751678484816440
    certificateBranch100 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254060048744448
    92449402181531733479266681991751678484816440
    535219075753024566196530477903604434224545792
    92449402181532050391916739049102052660617784
    ⟨98, of_decide_eq_true rfl⟩ certificateBranch101 certificateBranch102
    (by decide +kernel) certificateBranch101Checked certificateBranch102Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch103 : Certificate 149 1467 991 :=
  (.reject ⟨307, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch103Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420850757659676114944
    92449402181531733479266681987248078857445944
    certificateBranch103 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch99 : Certificate 149 1467 991 :=
  .split ⟨52, of_decide_eq_true rfl⟩ certificateBranch100
    certificateBranch103

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch99Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254060048744448
    92449402181531733479266681987248078857445944
    certificateBranch99 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254060048744448
    92449402181531733479266681987248078857445944
    535219075753024249283880420850757659676114944
    92449402181531733479266681991751678484816440
    ⟨52, of_decide_eq_true rfl⟩ certificateBranch100 certificateBranch103
    (by decide +kernel) certificateBranch100Checked certificateBranch103Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch104 : Certificate 149 1467 991 :=
  (.reject ⟨584, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch104Checked : Certificate.checkMask projection candidates clauses
    535219075753348767837538847573037216069320704
    92449402181207214925608255260464922836869688
    certificateBranch104 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch98 : Certificate 149 1467 991 :=
  .split ⟨108, of_decide_eq_true rfl⟩ certificateBranch99
    certificateBranch104

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch98Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254060048744448
    92449402181207214925608255260464922836869688
    certificateBranch98 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254060048744448
    92449402181207214925608255260464922836869688
    535219075753348767837538847573037216069320704
    92449402181531733479266681987248078857445944
    ⟨108, of_decide_eq_true rfl⟩ certificateBranch99 certificateBranch104
    (by decide +kernel) certificateBranch99Checked certificateBranch104Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch105 : Certificate 149 1467 991 :=
  (.reject ⟨144, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch105Checked : Certificate.checkMask projection candidates clauses
    535240853824507189345542076821129693214277632
    92427624109724274863946599285589289671336504
    certificateBranch105 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch97 : Certificate 149 1467 991 :=
  .split ⟨134, of_decide_eq_true rfl⟩ certificateBranch98
    certificateBranch105

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch97Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254060048744448
    92427624109724274863946599285589289671336504
    certificateBranch97 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254060048744448
    92427624109724274863946599285589289671336504
    535240853824507189345542076821129693214277632
    92449402181207214925608255260464922836869688
    ⟨134, of_decide_eq_true rfl⟩ certificateBranch98 certificateBranch105
    (by decide +kernel) certificateBranch98Checked certificateBranch105Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch106 : Certificate 149 1467 991 :=
  (.reject ⟨142, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch106Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283881601437874777460047872
    92427624109724274863945418693968572260033080
    certificateBranch106 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch96 : Certificate 149 1467 991 :=
  .split ⟨70, of_decide_eq_true rfl⟩ certificateBranch97
    certificateBranch106

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch96Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254060048744448
    92427624109724274863945418693968572260033080
    certificateBranch96 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254060048744448
    92427624109724274863945418693968572260033080
    535219075753024249283881601437874777460047872
    92427624109724274863946599285589289671336504
    ⟨70, of_decide_eq_true rfl⟩ certificateBranch97 certificateBranch106
    (by decide +kernel) certificateBranch97Checked certificateBranch106Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch107 : Certificate 149 1467 991 :=
  (.reject ⟨128, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch107Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846535535025455104
    92427624109724274863945418693687097283322424
    certificateBranch107 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch95 : Certificate 149 1467 991 :=
  .split ⟨48, of_decide_eq_true rfl⟩ certificateBranch96
    certificateBranch107

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch95Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254060048744448
    92427624109724274863945418693687097283322424
    certificateBranch95 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254060048744448
    92427624109724274863945418693687097283322424
    535219075753024249283880420846535535025455104
    92427624109724274863945418693968572260033080
    ⟨48, of_decide_eq_true rfl⟩ certificateBranch96 certificateBranch107
    (by decide +kernel) certificateBranch96Checked certificateBranch107Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch93 : Certificate 149 1467 991 :=
  .split ⟨27, of_decide_eq_true rfl⟩ certificateBranch94
    certificateBranch95

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch93Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    92427624109724274863945418693687097283322424
    certificateBranch93 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    92427624109724274863945418693687097283322424
    535219075753024249283880420846254060048744448
    92427624109724274863945418693687097417540152
    ⟨27, of_decide_eq_true rfl⟩ certificateBranch94 certificateBranch95
    (by decide +kernel) certificateBranch94Checked certificateBranch95Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch108 : Certificate 149 1467 991 :=
  (.reject ⟨759, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch108Checked : Certificate.checkMask projection candidates clauses
    624422056547146741850023293936847505938448384
    3224643315601782297802545603093651259400760
    certificateBranch108 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch92 : Certificate 149 1467 991 :=
  .split ⟨146, of_decide_eq_true rfl⟩ certificateBranch93
    certificateBranch108

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch92Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    3224643315601782297802545603093651259400760
    certificateBranch92 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    3224643315601782297802545603093651259400760
    624422056547146741850023293936847505938448384
    92427624109724274863945418693687097283322424
    ⟨146, of_decide_eq_true rfl⟩ certificateBranch93 certificateBranch108
    (by decide +kernel) certificateBranch93Checked certificateBranch108Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch109 : Certificate 149 1467 991 :=
  (.reject ⟨704, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch109Checked : Certificate.checkMask projection candidates clauses
    535219075753105378922295027527949848919670784
    3224643315520652659387938921397862254256696
    certificateBranch109 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch91 : Certificate 149 1467 991 :=
  .split ⟨106, of_decide_eq_true rfl⟩ certificateBranch92
    certificateBranch109

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch91Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    3224643315520652659387938921397862254256696
    certificateBranch91 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    3224643315520652659387938921397862254256696
    535219075753105378922295027527949848919670784
    3224643315601782297802545603093651259400760
    ⟨106, of_decide_eq_true rfl⟩ certificateBranch92 certificateBranch109
    (by decide +kernel) certificateBranch92Checked certificateBranch109Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch110 : Certificate 149 1467 991 :=
  (.reject ⟨664, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch110Checked : Certificate.checkMask projection candidates clauses
    535219118288320114401188353768079988885553152
    3224600780224787542080005999571933283230264
    certificateBranch110 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch90 : Certificate 149 1467 991 :=
  .split ⟨125, of_decide_eq_true rfl⟩ certificateBranch91
    certificateBranch110

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch90Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    3224600780224787542080005999571933283230264
    certificateBranch90 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    3224600780224787542080005999571933283230264
    535219118288320114401188353768079988885553152
    3224643315520652659387938921397862254256696
    ⟨125, of_decide_eq_true rfl⟩ certificateBranch91 certificateBranch110
    (by decide +kernel) certificateBranch91Checked certificateBranch110Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch111 : Certificate 149 1467 991 :=
  (.reject ⟨536, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch111Checked : Certificate.checkMask projection candidates clauses
    535219075753024883109180534960954808266129408
    3224600780224153716779891884871184931627576
    certificateBranch111 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch89 : Certificate 149 1467 991 :=
  .split ⟨99, of_decide_eq_true rfl⟩ certificateBranch90
    certificateBranch111

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch89Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    3224600780224153716779891884871184931627576
    certificateBranch89 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    3224600780224153716779891884871184931627576
    535219075753024883109180534960954808266129408
    3224600780224787542080005999571933283230264
    ⟨99, of_decide_eq_true rfl⟩ certificateBranch90 certificateBranch111
    (by decide +kernel) certificateBranch90Checked certificateBranch111Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch112 : Certificate 149 1467 991 :=
  (.reject ⟨345, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch112Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880430069626096769302528
    3224600780224153716779882661499148076851768
    certificateBranch112 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch88 : Certificate 149 1467 991 :=
  .split ⟨63, of_decide_eq_true rfl⟩ certificateBranch89
    certificateBranch112

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch88Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    3224600780224153716779882661499148076851768
    certificateBranch88 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    3224600780224153716779882661499148076851768
    535219075753024249283880430069626096769302528
    3224600780224153716779891884871184931627576
    ⟨63, of_decide_eq_true rfl⟩ certificateBranch89 certificateBranch112
    (by decide +kernel) certificateBranch89Checked certificateBranch112Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch113 : Certificate 149 1467 991 :=
  (.reject ⟨348, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch113Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880439292998133624078336
    3224600780224153716779864214755074367300152
    certificateBranch113 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch87 : Certificate 149 1467 991 :=
  .split ⟨64, of_decide_eq_true rfl⟩ certificateBranch88
    certificateBranch113

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch87Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    3224600780224153716779864214755074367300152
    certificateBranch87 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    3224600780224153716779864214755074367300152
    535219075753024249283880439292998133624078336
    3224600780224153716779882661499148076851768
    ⟨64, of_decide_eq_true rfl⟩ certificateBranch88 certificateBranch113
    (by decide +kernel) certificateBranch88Checked certificateBranch113Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch114 : Certificate 149 1467 991 :=
  (.reject ⟨17, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch114Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526752
    3224600780224153716779864214755074367300120
    certificateBranch114 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch86 : Certificate 149 1467 991 :=
  .split ⟨5, of_decide_eq_true rfl⟩ certificateBranch87
    certificateBranch114

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch86Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    3224600780224153716779864214755074367300120
    certificateBranch86 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    3224600780224153716779864214755074367300120
    535219075753024249283880420846254059914526752
    3224600780224153716779864214755074367300152
    ⟨5, of_decide_eq_true rfl⟩ certificateBranch87 certificateBranch114
    (by decide +kernel) certificateBranch87Checked certificateBranch114Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch115 : Certificate 149 1467 991 :=
  (.reject ⟨115, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch115Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059948081152
    3224600780224153716779864214755074333745688
    certificateBranch115 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch85 : Certificate 149 1467 991 :=
  .split ⟨25, of_decide_eq_true rfl⟩ certificateBranch86
    certificateBranch115

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch85Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    3224600780224153716779864214755074333745688
    certificateBranch85 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    3224600780224153716779864214755074333745688
    535219075753024249283880420846254059948081152
    3224600780224153716779864214755074367300120
    ⟨25, of_decide_eq_true rfl⟩ certificateBranch86 certificateBranch115
    (by decide +kernel) certificateBranch86Checked certificateBranch115Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch116 : Certificate 149 1467 991 :=
  (.reject ⟨495, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch116Checked : Certificate.checkMask projection candidates clauses
    535219075753024254235640577987775159511023616
    3224600780224148765019707073233974737248792
    certificateBranch116 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch84 : Certificate 149 1467 991 :=
  .split ⟨92, of_decide_eq_true rfl⟩ certificateBranch85
    certificateBranch116

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch84Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    3224600780224148765019707073233974737248792
    certificateBranch84 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    3224600780224148765019707073233974737248792
    535219075753024254235640577987775159511023616
    3224600780224153716779864214755074333745688
    ⟨92, of_decide_eq_true rfl⟩ certificateBranch85 certificateBranch116
    (by decide +kernel) certificateBranch85Checked certificateBranch116Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch117 : Certificate 149 1467 991 :=
  (.reject ⟨119, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch117Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059981635584
    3224600780224148765019707073233974670139928
    certificateBranch117 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch83 : Certificate 149 1467 991 :=
  .split ⟨26, of_decide_eq_true rfl⟩ certificateBranch84
    certificateBranch117

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch83Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    3224600780224148765019707073233974670139928
    certificateBranch83 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    3224600780224148765019707073233974670139928
    535219075753024249283880420846254059981635584
    3224600780224148765019707073233974737248792
    ⟨26, of_decide_eq_true rfl⟩ certificateBranch84 certificateBranch117
    (by decide +kernel) certificateBranch84Checked certificateBranch117Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch118 : Certificate 149 1467 991 :=
  (.reject ⟨350, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch118Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880457739742207333629952
    3224600780224148765019670179745827251036696
    certificateBranch118 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch82 : Certificate 149 1467 991 :=
  .split ⟨65, of_decide_eq_true rfl⟩ certificateBranch83
    certificateBranch118

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch82Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    3224600780224148765019670179745827251036696
    certificateBranch82 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    3224600780224148765019670179745827251036696
    535219075753024249283880457739742207333629952
    3224600780224148765019707073233974670139928
    ⟨65, of_decide_eq_true rfl⟩ certificateBranch83 certificateBranch118
    (by decide +kernel) certificateBranch83Checked certificateBranch118Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch119 : Certificate 149 1467 991 :=
  (.reject ⟨750, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch119Checked : Certificate.checkMask projection candidates clauses
    538006668902840577176572385630335105102774272
    437007630407820872327705395664782062789144
    certificateBranch119 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch81 : Certificate 149 1467 991 :=
  .split ⟨141, of_decide_eq_true rfl⟩ certificateBranch82
    certificateBranch119

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch81Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    437007630407820872327705395664782062789144
    certificateBranch81 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    437007630407820872327705395664782062789144
    538006668902840577176572385630335105102774272
    3224600780224148765019670179745827251036696
    ⟨141, of_decide_eq_true rfl⟩ certificateBranch82 certificateBranch119
    (by decide +kernel) certificateBranch82Checked certificateBranch119Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch120 : Certificate 149 1467 991 :=
  (.reject ⟨732, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch120Checked : Certificate.checkMask projection candidates clauses
    535306188038956009530527044745756592576659456
    349895344476060625681081496162249400656408
    certificateBranch120 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch80 : Certificate 149 1467 991 :=
  .split ⟨136, of_decide_eq_true rfl⟩ certificateBranch81
    certificateBranch120

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch80Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526720
    349895344476060625681081496162249400656408
    certificateBranch80 = true := by
  exact Certificate.checkMask_split projection candidates clauses
    535219075753024249283880420846254059914526720
    349895344476060625681081496162249400656408
    535306188038956009530527044745756592576659456
    437007630407820872327705395664782062789144
    ⟨136, of_decide_eq_true rfl⟩ certificateBranch81 certificateBranch120
    (by decide +kernel) certificateBranch81Checked certificateBranch120Checked

/-- A subtree of the certificate covering the possible profiles. -/
noncomputable def certificateBranch121 : Certificate 149 1467 991 :=
  (.reject ⟨698, of_decide_eq_true rfl⟩)

/-- Verification at the partial assignment inherited from this subtree’s ancestors. -/
theorem certificateBranch121Checked : Certificate.checkMask projection candidates clauses
    535219075753024249283880420846254059914526728
    349895344476060625681081496162249400656400
    certificateBranch121 = true := by
  -- Check the closed subtree by computation in the kernel.
  decide +kernel

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
