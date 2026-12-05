/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinGaugeAdjoint
public import LeanPool.ExoticFourSphere.Yamabe.Dirac.DirectSumDef
public import LeanPool.ExoticFourSphere.Yamabe.Dirac.Matter
public import LeanPool.ExoticFourSphere.Yamabe.AntiSelfDual.DiracBlock
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Gram.Basic

/-!
# The Dirac representation for augmented gauge-fixed equations
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section

open scoped Yamabe.NormedInstances

namespace Yamabe.Gauge

open Yamabe.Manifolds Yamabe.Monopole Yamabe.Dirac

/-- Abbreviation for `AntiSelfDual.Source GaugeAlgebra × Spinor`. -/
abbrev AugmentedDomain := AntiSelfDual.Source GaugeAlgebra × Spinor
/-- Abbreviation for `AntiSelfDual.Target GaugeAlgebra × Spinor`. -/
abbrev AugmentedTarget := AntiSelfDual.Target GaugeAlgebra × Spinor

/-- Anti-self-dual Dirac representation twisted by gauge adjoint. -/
@[implicit_reducible]
def asdSymbol : CliffordPair SpinGaugeGroup.rotRep (AntiSelfDual.Source GaugeAlgebra)
    (AntiSelfDual.Target GaugeAlgebra) :=
  AntiSelfDual.block SpinGaugeGroup.rot SpinGaugeGroup.adGauge (Gram.std GaugeAlgebra)
    (IsGram.std GaugeAlgebra) SpinGaugeGroup.inner_adGauge

/-- Its negative-gradient slice. Formal adjoint gives Coulomb row. -/
@[implicit_reducible]
def gradientSymbol : CliffordAction SpinGaugeGroup.rotRep GaugeAlgebra
    (AntiSelfDual.Source GaugeAlgebra) :=
  AntiSelfDual.gradBlock SpinGaugeGroup.rot SpinGaugeGroup.adGauge (Gram.std GaugeAlgebra)
    (IsGram.std GaugeAlgebra) SpinGaugeGroup.inner_adGauge

/-- The full Dirac representation: anti-self-dual plus matter. -/
@[implicit_reducible]
def fullSymbol : CliffordPair SpinGaugeGroup.rotRep AugmentedDomain AugmentedTarget :=
  asdSymbol.prod spinorCliffordPair

end Yamabe.Gauge

end

end

end ExoticFourSphere
