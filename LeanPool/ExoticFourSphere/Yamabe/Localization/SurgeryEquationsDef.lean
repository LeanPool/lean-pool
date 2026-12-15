/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.CountTransfer.Compatibility
public import LeanPool.ExoticFourSphere.Yamabe.Localization.CapReplacementDef
public import LeanPool.ExoticFourSphere.Yamabe.Localization.EquationConstructionDef
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.FamilyDef

/-! Stages equipped with equation data through the old-slope path. -/

namespace ExoticFourSphere

@[expose] public noncomputable section

open Set Filter Topology

namespace Yamabe.Localization

open Manifolds Monopole
open scoped Yamabe.NormedInstances
open TorusCap

/--
Data for surgery family consisting of `q₂`, `fam`, `associatedEquation`, `surgery`, `cap`,
`synth₂`.
-/
structure SurgeryFamily (s : CountTransfer) (g : InitialCapMatching s.toPairedFillings)
    (bE : HybridGeometry s.exterior) (b₃ : HybridGeometry (s.filling .new)) (B : ℝ) (t : ℝ →
      ℝ) where
  /-- Q of `SurgeryFamily`, of type `ℝ → Equation (s.filling .old)`. -/
  q₂ : ℝ → Equation (s.filling .old)
  fam : Equation.RegularFamily (s.rotationBundle .old).bundle q₂
  associatedEquation : ∀ z, (g.b₂ z).AssociatedEquation (s.orientation .old) (s.rotationBundle
    .old).bundle (q₂ z) B (t z)
  surgery : q₂ 1 = s.equation .old
  cap : ∀ z, Solder.rotate (s.capGauge .old)
    (Solder.pull (s.glue .old).right (q₂ z).solderForm) = g.capFrame z
  synth₂ : (g.b₂ 1).AssociatedEquation (s.orientation .old) (s.rotationBundle .old).bundle
    (s.equation .old) B (t 1)
  synthE : bE.AssociatedEquation s.exteriorOrientation s.exteriorBundle.bundle
    s.exteriorEquation B (t 1)
  synth₃ : b₃.AssociatedEquation (s.orientation .new) (s.rotationBundle .new).bundle (s.equation
    .new) B (t 1)

end Yamabe.Localization

end

end ExoticFourSphere
