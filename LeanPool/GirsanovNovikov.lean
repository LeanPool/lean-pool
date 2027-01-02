/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.GirsanovNovikov.Bounded
public import LeanPool.GirsanovNovikov.FollmerEntropy
public import LeanPool.GirsanovNovikov.GroupAveraging
public import LeanPool.GirsanovNovikov.Novikov
public import LeanPool.GirsanovNovikov.TanakaReflection
public import LeanPool.GirsanovNovikov.Vector

/-!
# Girsanov's theorem under Novikov's condition

Source: doi:10.1137/1117088
Authors: C. Vuong
Status: verified
Main declarations: `ProbabilityTheory.integral_wienerDriftDensity_of_novikov`,
  `ProbabilityTheory.setIntegral_wienerDriftDensity_eq_of_novikov`,
  `ProbabilityTheory.hasLaw_sub_withDensity_wienerDriftDensity_of_novikov`,
  `ProbabilityTheory.indep_sub_withDensity_wienerDriftDensity_of_novikov`,
  `ProbabilityTheory.integral_wienerDriftDensityVec_of_novikov`,
  `ProbabilityTheory.setIntegral_wienerDriftDensityVec_eq_of_novikov`,
  `ProbabilityTheory.hasLaw_sub_withDensity_wienerDriftDensityVec_of_novikov`,
  `ProbabilityTheory.indep_sub_withDensity_wienerDriftDensityVec_of_novikov`,
  `ProbabilityTheory.klDiv_withDensity_wienerDriftDensity_left`,
  `ProbabilityTheory.klDiv_withDensity_wienerDriftDensity_right`,
  `ProbabilityTheory.isFilteredPreBrownianReal_withDensity_wienerDriftDensity`,
  `ProbabilityTheory.klDiv_map_wienerDriftPath_le`,
  `ProbabilityTheory.klDiv_map_wienerDriftPath_eq_iff`,
  `ProbabilityTheory.exists_tendsto_signRiemannSum`,
  `ProbabilityTheory.isFilteredPreBrownianReal_tanakaMap`,
  `ProbabilityTheory.not_exists_measurable_ae_eq_tanakaMap`
Tags: brownian-motion, girsanov-theorem, novikov-condition, relative-entropy, stochastic-integral
MSC: 60H05, 60J65, 60G44, 94A17
-/
