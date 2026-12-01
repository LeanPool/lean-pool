/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41FixedOutputUmegaki
public import LeanPool.C149.C149DRE41NoisyOutputOrder
public import LeanPool.C149.C149GeneralQubitDerivatives
public import LeanPool.C149.C149PhysicalProfileSupremum
public import LeanPool.C149.C149QubitFaithfulExactLower
public import LeanPool.C149.C149QubitPhysicalProfileLower

/-! Shared preparation model and literal definition bindings for the C149 results. -/

@[expose] public section
noncomputable section

namespace C149Pilot.Noise
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open C149.DRE41.NoisyOutputOrder

/-- The rank-one diagonal projector onto the given binary label. -/
def labelProjector (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun j => if j=i then 1 else 0

/-- The label projector conjugated by the supplied preparation matrix. -/
def purePreparation (V : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ := V*labelProjector i*Vᴴ

/-- Eventual positivity, normalization, lower spectral bounds and
convergence for the two noisy preparations. -/
def SourceNoise (c α β κ K : ℝ)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ᶠ T : ℝ in atTop,
    (σ₀ T).PosSemidef ∧ (σ₁ T).PosSemidef ∧
    trace (σ₀ T)=1 ∧ trace (σ₁ T)=1 ∧
    (κ*Real.exp (-T*α)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ T ∧
    (κ*Real.exp (-T*β)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ T ∧
    ‖σ₀ T-purePreparation (canonicalQubitFrame c) 0‖ ≤ K*Real.exp (-T*α) ∧
    ‖σ₁ T-purePreparation (canonicalQubitFrame c) 1‖ ≤ K*Real.exp (-T*β)
end C149Pilot.Noise

namespace C149PortBinding

section
open Matrix Filter C149.DRE41.NoisyOutputOrder
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

/-- Literal definition binding for `C149Pilot.Noise.SourceNoise`. -/
theorem pilot_noise (c α β κ K : ℝ)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    C149Pilot.Noise.SourceNoise c α β κ K σ₀ σ₁ ↔ (
    ∀ᶠ T : ℝ in atTop,
        (σ₀ T).PosSemidef ∧ (σ₁ T).PosSemidef ∧
        trace (σ₀ T)=1 ∧ trace (σ₁ T)=1 ∧
        (κ*Real.exp (-T*α)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ T ∧
        (κ*Real.exp (-T*β)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ T ∧
        ‖σ₀ T-C149Pilot.Noise.purePreparation (canonicalQubitFrame c) 0‖ ≤ K*Real.exp (-T*α) ∧
        ‖σ₁ T-C149Pilot.Noise.purePreparation (canonicalQubitFrame c) 1‖ ≤ K*Real.exp (-T*β)) := by
  rfl
end

section
open Matrix C003B.QuantumEntropy C149.PhysicalHS C149.DRE41.NoisyOutputOrder
open C149.DRE44.PhysicalProfileSupremum
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

omit [Nonempty H] in
/-- Literal definition binding for `C149.DRE44.PhysicalProfileSupremum.noisyOutputValue`. -/
theorem noisy_output (σ₀ σ₁ : Matrix (Fin 2) (Fin 2) ℂ) (P : PSDPair H) :
    C149.DRE44.PhysicalProfileSupremum.noisyOutputValue σ₀ σ₁ P = (
    quantumRelEntropy
        (preparedOutput σ₀ σ₁ (physicalLabelBlock P.comparison 0)
          (physicalLabelBlock P.comparison 1))
        (preparedOutput σ₀ σ₁ (physicalLabelBlock P.reference 0)
          (physicalLabelBlock P.reference 1))) := by
  rfl
end

section
open Matrix Filter C149.DRE41.NoisyOutputOrder
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

/-- Literal definition binding for `C149.DRE41.FixedOutputUmegaki.SourceNoise`. -/
theorem native_noise (c α β κ K : ℝ)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    C149.DRE41.FixedOutputUmegaki.SourceNoise c α β κ K σ₀ σ₁ ↔ (
    ∀ᶠ T : ℝ in atTop,
        (σ₀ T).PosSemidef ∧ (σ₁ T).PosSemidef ∧
        trace (σ₀ T)=1 ∧ trace (σ₁ T)=1 ∧
        (κ*Real.exp (-T*α)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ T ∧
        (κ*Real.exp (-T*β)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ T ∧
        ‖σ₀ T - C149.DRE41.NoisyOutputOrder.purePreparation (canonicalQubitFrame c) 0‖ ≤
          K * Real.exp (-T * α) ∧
        ‖σ₁ T - C149.DRE41.NoisyOutputOrder.purePreparation (canonicalQubitFrame c) 1‖ ≤
          K * Real.exp (-T * β)) := by
  rfl
end

section
open C149.DRE44.QubitFaithfulExactLower

/-- Literal definition binding for `C149.DRE44.QubitPhysicalProfileLower.angleMaximum`. -/
theorem angle_maximum (p q c alpha beta xi : ℝ) :
    C149.DRE44.QubitPhysicalProfileLower.angleMaximum p q c alpha beta xi = (
    sSup ((fun z => fixedZValue p q c alpha beta z xi) '' Set.Icc (4*p*q) 1)) := by
  rfl
end

section
open C149.GeneralQubitScalar
variable (P : Params)

/-- Literal definition binding for `C149.GeneralQubitScalar.Params.d`. -/
theorem qubit_d :
    C149.GeneralQubitScalar.Params.d P = (
    4*P.p*P.q) := by
  rfl
end

section
open C149.GeneralQubitScalar
variable (P : Params)

/-- Literal definition binding for `C149.GeneralQubitScalar.Params.mp`. -/
theorem mass_derivative (z : ℝ) :
    C149.GeneralQubitScalar.Params.mp P z = (
    1/2+(2*z-P.d)/(4*P.rad z)) := by
  rfl
end

end C149PortBinding
