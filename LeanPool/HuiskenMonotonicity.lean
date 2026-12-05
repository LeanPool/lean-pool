/-
Copyright (c) 2026 Kashif Rasul. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kashif Rasul
-/

module

public import LeanPool.HuiskenMonotonicity.HeatKernel
public import LeanPool.HuiskenMonotonicity.MetricEvolution
public import LeanPool.HuiskenMonotonicity.SmoothImmersionFamily

/-!
# Heat kernel and local immersion calculus for Huisken's monotonicity formula

Source: doi:10.4310/jdg/1214444099, url:https://github.com/kashif/huisken-monotonicity/tree/3d4cea4e3c1d665e0d39683325bdcf3d434a734c
Authors: Kashif Rasul
Status: verified
Main declarations: `HuiskenMonotonicity.backwardHeatEquation_dimension_defect`,
  `HuiskenMonotonicity.tangentialDivergence_of_isNormalAlong`,
  `HuiskenMonotonicity.tangentialDivergence_tangentialPart_position`,
  `HuiskenMonotonicity.hasDerivAt_contracted_frameGram`
Tags: mean-curvature-flow, gaussian-heat-kernel, immersion
MSC: 53E10, 53A07, 35K08
-/
