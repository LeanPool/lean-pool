/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Operator
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinAxes
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Solder.FrameConnection
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.FormCovariantDerivative

/-!
# Linearization of the monopole equations

The principal operator is defined relative to a gauge connection and uses
the Levi-Civita spin connection. It agrees with any linearization up to a
zeroth-order term. The whole nonlinear operator (after centering at the
gauge connection) is the principal operator plus a zeroth-order term.
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

namespace Yamabe.Monopole

open Yamabe.Manifolds Set
open scoped Yamabe.NormedInstances

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The self-dual components covariant exterior derivative. -/
def dPlusW (B : Bundle X SpinGaugeGroup) (θ : Solder X E4) (A : Connection X AdjointGaugeGroup)
    (a : X → TangentFiber X →L[ℝ] GaugeAlgebra) (s : Set X) : X → DualityComponents GaugeAlgebra :=
  θ.sd (B.gaugeAlgebraBundle.covariantExteriorWithin (Connection.ad AdjointGaugeGroup A) (fun x
    => Alternating.of1 (a x)) s)

/-- Abbreviation for `dPlusW B θ A a univ`. -/
abbrev dPlus (B : Bundle X SpinGaugeGroup) (θ : Solder X E4) (A : Connection X AdjointGaugeGroup)
    (a : X → TangentFiber X →L[ℝ] GaugeAlgebra) := dPlusW B θ A a univ

/-- Spin+gauge connection contribution to the Dirac operator. -/
def Spinor.diracTerm (θ : E →L[ℝ] E4) (a : E →L[ℝ] Lie SpinGaugeGroup) (v : Spinor) : Spinor :=
  Dirac.contractSymbol Spinor.cliff (((SpinGaugeGroup.pos.dLie : _ →L[ℝ] Spinor →L[ℝ] Spinor) ∘L
    a).flip v
    ∘L θ.inverse)

namespace Equation

/-- Linearized monopole operator. -/
def linearizationWithin (q : Equation X) (B : Bundle X SpinGaugeGroup) (z dz : Configuration X)
    (s : Set X) : Output X :=
  fun x =>
    (dPlusW B q.solderForm z.A dz.A s x - fderiv ℝ (q.prescription x) (z.v x) (dz.v x),
      q.diracWithin B z.A dz.v s x +
      Spinor.diracTerm (q.solderForm x) (ContinuousLinearMap.prod 0 (dz.A x)) (z.v x))

/-- Abbreviation for `q.linearizationWithin B z dz univ`. -/
abbrev linearization (q : Equation X) (B : Bundle X SpinGaugeGroup) (z dz : Configuration X) :=
    q.linearizationWithin B z dz univ

end Equation

/-- Principal operator for the monopole equations. -/
def principalWithin (B : Bundle X SpinGaugeGroup) (θ : Solder X E4)
    (A : Connection X AdjointGaugeGroup)
    (z : Configuration X) (s : Set X) : Output X :=
  fun x =>
    (dPlusW B θ A z.A s x,
      Dirac.operatorWithin Spinor.cliff θ SpinGaugeGroup.pos B (joinConn (θ.leviCivitaWithin
        B.rotationBundle s) A) z.v s x)

/-- Abbreviation for `principalWithin B θ A z univ`. -/
abbrev principalOp (B : Bundle X SpinGaugeGroup) (θ : Solder X E4)
    (A : Connection X AdjointGaugeGroup) (z : Configuration X) :=
  principalWithin B θ A z univ

/-- Quadratic term in gauge curvature. -/
def GaugeAlgebra.curvTerm (a : E →L[ℝ] GaugeAlgebra) : Alternating E GaugeAlgebra 2 :=
  (2⁻¹ : ℝ) • Alternating.wedge (Lie.ad AdjointGaugeGroup) (Alternating.of1 a) (Alternating.of1 a)

namespace Equation

/-- Zeroth-order term in the monopole equations, after centering at (A,0). -/
def zeroW (q : Equation X) (B : Bundle X SpinGaugeGroup) (A : Connection X AdjointGaugeGroup)
    (s : Set X) (x : X)
    (z : ConfigurationFiber X) : EquationFiber :=
  (q.FplusWithin B A s x + DualityComponents.plusVia (q.solderForm x) (GaugeAlgebra.curvTerm
    z.1) - q.prescription x z.2,
    Spinor.diracTerm (q.solderForm x) ((q.rotationConnection x - q.solderForm.leviCivitaWithin
      B.rotationBundle s x).prod z.1) z.2)

/-- Abbreviation for `q.zeroW B A univ`. -/
abbrev zero (q : Equation X) (B : Bundle X SpinGaugeGroup)
    (A : Connection X AdjointGaugeGroup) := q.zeroW B A univ

end Equation

end Yamabe.Monopole

end

end

end ExoticFourSphere
