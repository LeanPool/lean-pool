/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.NativeMomentum
public import LeanPool.SchrodingerPoissonConvergence.Bounds

/-! # Continuum current and stress from the retained C19 envelope row -/

@[expose] public section

namespace C19Madelung

open Complex C19SchrodingerPoisson LeanGauge.Matter
open scoped ComplexConjugate
noncomputable section

/-- Coefficient of the continuum Laplacian in the slow envelope equation. -/
def kinetic : ℝ := 6 / 19

/-- Real part of the scalar Hermitian pairing. -/
def realPair (u v : ℂ) : ℝ := (conj u * v).re

/-- Slow matter derivative prescribed by the envelope equation. -/
def envelopeRate (z lap : ℂ) (V : ℝ) : ℂ :=
  I * (kinetic * lap - (V : ℂ) * z)

theorem envelope_rate_iff (z dz lap : ℂ) (V : ℝ) :
    matterEquation z dz lap V ↔ dz = envelopeRate z lap V := by
  rw [matter_equation_iff]
  unfold envelopeRate kinetic
  push_cast
  constructor
  · intro h
    calc
      dz = -I * (I * dz) := by rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
      _ = _ := by rw [h]; ring
  · intro h
    rw [h, ← mul_assoc, I_mul_I]
    ring

/-- Product rule for the phase pairing used by the native area current. -/
def bondRate (x y dx dy : ℂ) : ℝ := cross dx y + cross x dy

theorem envelope_bond_rate (x y Lx Ly : ℂ) (Vx Vy : ℝ) :
    bondRate x y (envelopeRate x Lx Vx) (envelopeRate y Ly Vy) =
      kinetic * (realPair x Ly - realPair Lx y) - (Vy - Vx) * realPair x y := by
  simp [bondRate, envelopeRate, realPair, cross, Complex.mul_re, Complex.mul_im]
  ring

/-- Values of the spatial derivatives of the common matter envelope at a point.
The differentiated Laplacian uses the same envelope as the gradient and Hessian. -/
structure MatterJet where
  /-- Value of the matter envelope. -/
  value : ℂ
  /-- Coordinate derivatives of the matter envelope. -/
  grad : Fin 3 → ℂ
  /-- Coordinate Hessian of the matter envelope. -/
  hess : Fin 3 → Fin 3 → ℂ
  /-- Gradient of the traced Hessian. -/
  gradLap : Fin 3 → ℂ

/-- Trace of the matter Hessian at the comparison point. -/
def MatterJet.lap (A : MatterJet) : ℂ := ∑ b, A.hess b b

/-- Squared magnitude of the local matter envelope. -/
def MatterJet.density (A : MatterJet) : ℝ := normSq A.value

/-- Gradient of the squared envelope magnitude. -/
def MatterJet.densityGrad (A : MatterJet) (a : Fin 3) : ℝ :=
  2 * realPair A.value (A.grad a)

/-- Hessian of the squared envelope magnitude. -/
def MatterJet.densityHess (A : MatterJet) (a b : Fin 3) : ℝ :=
  2 * (realPair (A.grad b) (A.grad a) + realPair A.value (A.hess a b))

/-- Phase-current component along a coordinate direction. -/
def MatterJet.current (A : MatterJet) (a : Fin 3) : ℝ :=
  cross A.value (A.grad a)

/-- Polynomial momentum stress of the complex matter envelope. -/
def MatterJet.stress (A : MatterJet) (a b : Fin 3) : ℝ :=
  kinetic * (realPair (A.grad a) (A.grad b) - realPair A.value (A.hess a b))

/-- The contracted product rule for the divergence of the stress. The
two terms differentiating one gradient and one undifferentiated value cancel. -/
def MatterJet.stressDivergence (A : MatterJet) (a : Fin 3) : ℝ :=
  kinetic * ((∑ b, (realPair (A.hess a b) (A.grad b) +
    realPair (A.grad a) (A.hess b b) - realPair (A.grad b) (A.hess a b))) -
    realPair A.value (A.gradLap a))

theorem realPair_comm (x y : ℂ) : realPair x y = realPair y x := by
  simp [realPair, Complex.mul_re]
  ring

theorem realPair_sum {ι : Type*} (s : Finset ι) (x : ℂ) (y : ι → ℂ) :
    realPair x (∑ b ∈ s, y b) = ∑ b ∈ s, realPair x (y b) := by
  simp [realPair, Finset.mul_sum, Complex.re_sum]

theorem MatterJet.stress_divergence_eq (A : MatterJet) (a : Fin 3) :
    A.stressDivergence a =
      kinetic * (realPair (A.grad a) A.lap - realPair A.value (A.gradLap a)) := by
  unfold MatterJet.stressDivergence MatterJet.lap
  rw [realPair_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro b _
  rw [realPair_comm (A.hess a b) (A.grad b)]
  ring

/-- Differentiating the common envelope equation gives the gradient rate,
including the derivative of the live regulator potential. -/
def MatterJet.gradientRate (A : MatterJet) (V dV : ℝ) (a : Fin 3) : ℂ :=
  envelopeRate (A.grad a) (A.gradLap a) V - I * (dV : ℂ) * A.value

theorem MatterJet.continuum_momentum_balance (A : MatterJet) (V dV : ℝ)
    (a : Fin 3) :
    bondRate A.value (A.grad a) (envelopeRate A.value A.lap V)
        (A.gradientRate V dV a) + A.stressDivergence a = -A.density * dV := by
  rw [A.stress_divergence_eq]
  simp [bondRate, MatterJet.gradientRate, envelopeRate, realPair, cross,
    MatterJet.density, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem MatterJet.continuity (A : MatterJet) (V : ℝ) :
    2 * realPair A.value (envelopeRate A.value A.lap V) +
      2 * kinetic * cross A.value A.lap = 0 := by
  simp [envelopeRate, realPair, cross, Complex.mul_re, Complex.mul_im]
  ring

/-- The stress also makes sense at nodes, in its polynomial envelope form. -/
theorem MatterJet.stress_envelope (A : MatterJet) (a b : Fin 3) :
    A.stress a b =
      2 * kinetic * realPair (A.grad a) (A.grad b) -
        (kinetic / 2) * A.densityHess a b := by
  unfold MatterJet.stress MatterJet.densityHess
  rw [realPair_comm (A.grad b) (A.grad a)]
  ring

theorem polarization_identity (z x y : ℂ) :
    normSq z * realPair x y =
      realPair z x * realPair z y + cross z x * cross z y := by
  simp [realPair, cross, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Quantum part of the Madelung stress at positive density. -/
def MatterJet.quantumStress (A : MatterJet) (a b : Fin 3) : ℝ :=
  (kinetic / 2) * (A.densityGrad a * A.densityGrad b / A.density - A.densityHess a b)

/-- At positive density the native-envelope stress splits into convection
and the quantum stress of the Madelung variables. -/
theorem MatterJet.stress_madelung (A : MatterJet) (a b : Fin 3)
    (hρ : A.density ≠ 0) :
    A.stress a b = 2 * kinetic * A.current a * A.current b / A.density +
      A.quantumStress a b := by
  have h := polarization_identity A.value (A.grad a) (A.grad b)
  change A.density * _ = _ at h
  rw [A.stress_envelope]
  unfold MatterJet.quantumStress MatterJet.densityGrad MatterJet.current
  field_simp [hρ]
  linear_combination 4 * kinetic * h

end
end C19Madelung
