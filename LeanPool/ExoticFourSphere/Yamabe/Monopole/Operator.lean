/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Equation
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.DualityComponentsDefs
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Configurations
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.CliffordSymbol
public import LeanPool.ExoticFourSphere.Yamabe.Dirac.Operator

/-!
# The monopole operator

Raw formulae, using covariant derivatives within a set. Away from a
sufficiently-regular locus they need not have any valid interpretation.
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

namespace Yamabe.Monopole

open Yamabe.Manifolds Set
open scoped Yamabe.NormedInstances

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Equation

/-- Extend a gauge connection to a combined connection via the background
spin connection. -/
abbrev conn (q : Equation X) (A : Connection X AdjointGaugeGroup) :
    Connection X SpinGaugeGroup := joinConn q.rotationConnection A

variable (q : Equation X) (B : Bundle X SpinGaugeGroup)

section

variable (A : Connection X AdjointGaugeGroup)

/-- Self-dual gauge curvature. -/
def FplusWithin (s : Set X) : X → DualityComponents GaugeAlgebra :=
  q.solderForm.sd (B.adjointGaugeBundle.curvatureWithin A s)

/-- Abbreviation for `q.FplusWithin B A univ`. -/
abbrev Fplus := q.FplusWithin B A univ

/-- Anti-self-dual gauge curvature. -/
def FminusWithin (s : Set X) : X → DualityComponents GaugeAlgebra :=
  q.solderForm.asd (B.adjointGaugeBundle.curvatureWithin A s)

/-- Abbreviation for `q.FminusWithin B A univ`. -/
abbrev Fminus := q.FminusWithin B A univ

variable (v : X → Spinor)

/-- Covariant derivative of a positive spinor. -/
def nablaW (s : Set X) : X → TangentFiber X →L[ℝ] Spinor :=
  B.positiveSpinors.covariantDerivativeWithin (Connection.push SpinGaugeGroup.pos (q.conn A)) v s

/-- Abbreviation for `q.nablaW B A v univ`. -/
abbrev nabla := q.nablaW B A v univ

/-- Positive Dirac operator with gauge potential `A`. -/
def diracWithin (s : Set X) : X → Spinor :=
  Dirac.operatorWithin Spinor.cliff q.solderForm SpinGaugeGroup.pos B (q.conn A) v s

/-- Abbreviation for `q.diracWithin B A v univ`. -/
abbrev dirac := q.diracWithin B A v univ

end

/-- Monopole residual: self-dual components curvature minus prescribed value, and Dirac. -/
def operatorWithin (z : Configuration X) (s : Set X) : Output X :=
  fun x => (q.FplusWithin B z.A s x - q.prescription x (z.v x), q.diracWithin B z.A z.v s x)

/-- Abbreviation for `q.operatorWithin B z univ`. -/
abbrev operator (z : Configuration X) := q.operatorWithin B z univ

theorem operatorWithin_eq_zero (z : Configuration X) (s : Set X) (x : X) :
    q.operatorWithin B z s x = 0 ↔
      q.FplusWithin B z.A s x = q.prescription x (z.v x) ∧ q.diracWithin B z.A z.v s x = 0 := by
  unfold operatorWithin
  rw [Prod.ext_iff]
  exact and_congr_left fun _ => sub_eq_zero

end Equation

end Yamabe.Monopole

end

end

end ExoticFourSphere
