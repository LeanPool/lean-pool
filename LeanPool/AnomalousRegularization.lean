/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/

module

public import LeanPool.AnomalousRegularization.Statements.Main.InteriorRegularity
public import LeanPool.AnomalousRegularization.Statements.Main.UniformAnomalousDissipation
public import LeanPool.AnomalousRegularization.Statements.Main.InteriorRegularityAndDissipation
public import LeanPool.AnomalousRegularization.Statements.Main.InteriorRegularityConstruction
public import LeanPool.AnomalousRegularization.Statements.Main.UniformAnomalousDissipationConstruction
public import LeanPool.AnomalousRegularization.Statements.Main.LocalInteriorRegularity
public import LeanPool.AnomalousRegularization.Statements.Main.VanishingDiffusivityLimits
public import LeanPool.AnomalousRegularization.Statements.Main.VanishingDiffusivityLimitsLocal
public import LeanPool.AnomalousRegularization.Statements.Construction.ExistsFastProfile
public import LeanPool.AnomalousRegularization.Statements.Construction.ExistsOCStreamSeq
public import LeanPool.AnomalousRegularization.Proofs.PaperFacing.MainResults

/-!
# Anomalous regularization of passive scalars up to the Obukhov–Corrsin exponent

Source: url:https://hexagonmath.org/2611.00165v1
Authors: Scott Armstrong, Vlad Vicol
Status: verified
Main declarations: `AVRegularity.PaperFacing.paper_main_results`,
  `AVRegularity.interior_regularity_and_dissipation`, `AVRegularity.local_interior_regularity`,
  `AVRegularity.vanishing_diffusivity_limits`, `AVRegularity.vanishing_diffusivity_limits_local`
Tags: advection-diffusion, anomalous-dissipation, homogenization, transport-equations
MSC: 35B65, 35B27, 35Q35, 76F25
-/
