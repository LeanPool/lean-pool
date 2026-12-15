/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ThermalMatrix
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.CStarAlgebra.Basic

/-!
Source DRE13 §2 Eq. (9), derived for the actual finite diagonal Hamiltonian
matrix exponential. The L2 operator norm is retained. The source's real-time
thermal-kernel method is established prior art credited to Ding–Li–Lin [S2].
This component proves dynamics/derivative estimates for arbitrary complex A;
it does not establish the full scalar-weight or Theorem A norm bound.
-/

@[expose] public section

open Matrix Set MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology
namespace C113.ThermalDynamics
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]
open C113.ThermalMatrix

/-- The source commutator [H,A], for H diagonal with arbitrary real energies. -/
def commutator (E : n → ℝ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  C113.diagonalHamiltonian E * A - A * C113.diagonalHamiltonian E

omit [Fintype n] in
lemma diagonalHamiltonian_selfAdjoint (E : n → ℝ) :
    IsSelfAdjoint (C113.diagonalHamiltonian E) := by
  change (C113.diagonalHamiltonian E)ᴴ = C113.diagonalHamiltonian E
  simp [C113.diagonalHamiltonian]

/-- The actual real-time exponential is unitary. -/
theorem timeExp_mem_unitary (E : n → ℝ) (t : ℝ) :
    timeExp E t ∈ unitary (Matrix n n ℂ) := by
  let X : Matrix n n ℂ := ((t : ℂ) * Complex.I) • C113.diagonalHamiltonian E
  have hx : Xᴴ = -X := by
    dsimp [X]
    have hH : (C113.diagonalHamiltonian E)ᴴ = C113.diagonalHamiltonian E :=
      (diagonalHamiltonian_selfAdjoint E).isHermitian
    simp [Matrix.conjTranspose_smul, hH]
  change NormedSpace.exp X ∈ unitary (Matrix n n ℂ)
  rw [Unitary.mem_iff]
  change (NormedSpace.exp X)ᴴ * NormedSpace.exp X = 1 ∧
    NormedSpace.exp X * (NormedSpace.exp X)ᴴ = 1
  rw [← Matrix.exp_conjTranspose, hx,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right]
  simp

/-- Actual conjugation preserves the genuine L2 operator norm. -/
theorem norm_tau (E : n → ℝ) (t : ℝ) (A : Matrix n n ℂ) : ‖tau E t A‖ = ‖A‖ := by
  rw [tau, CStarRing.norm_mul_mem_unitary _ (timeExp_mem_unitary E (-t)),
    CStarRing.norm_mem_unitary_mul _ (timeExp_mem_unitary E t)]

lemma timeExp_real_smul (E : n → ℝ) (t : ℝ) :
    timeExp E t = NormedSpace.exp (t • (Complex.I • C113.diagonalHamiltonian E)) := by
  rw [timeExp]
  congr 1
  ext i j
  simp [Complex.real_smul]
  ring

lemma hasDerivAt_timeExp (E : n → ℝ) (t : ℝ) :
    HasDerivAt (timeExp E)
      (Complex.I • (timeExp E t * C113.diagonalHamiltonian E)) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ)
    (Complex.I • C113.diagonalHamiltonian E) t
  simp_rw [← timeExp_real_smul] at h
  simpa only [Matrix.mul_smul] using h

lemma timeExp_commute_hamiltonian (E : n → ℝ) (t : ℝ) :
    Commute (timeExp E t) (C113.diagonalHamiltonian E) := by
  rw [timeExp_eq_diagonal, C113.diagonalHamiltonian]
  exact Matrix.commute_diagonal _ _

/-- The genuine derivative of the actual conjugation evolution. -/
theorem hasDerivAt_tau (E : n → ℝ) (A : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ tau E u A)
      (Complex.I • tau E t (commutator E A)) t := by
  have h₁ := (hasDerivAt_timeExp E t).mul_const A
  have h₂ := (hasDerivAt_timeExp E (-t)).scomp t ((hasDerivAt_id t).neg)
  have h := h₁.mul h₂
  change HasDerivAt (fun u : ℝ ↦ tau E u A) _ t at h
  convert h using 1
  simp only [commutator, tau, Function.comp_apply, neg_smul, one_smul, mul_neg,
    Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, ← smul_add]
  congr 1
  rw [(timeExp_commute_hamiltonian E (-t)).eq]
  noncomm_ring

/-- The derivative's actual L2 operator norm is exactly the commutator norm. -/
theorem norm_tau_derivative (E : n → ℝ) (A : Matrix n n ℂ) (t : ℝ) :
    ‖Complex.I • tau E t (commutator E A)‖ = ‖commutator E A‖ := by
  rw [norm_smul, norm_tau, Complex.norm_I, one_mul]

lemma deriv_tau (E : n → ℝ) (A : Matrix n n ℂ) (t : ℝ) :
    deriv (fun u : ℝ ↦ tau E u A) t = Complex.I • tau E t (commutator E A) :=
  (hasDerivAt_tau E A t).deriv

theorem norm_deriv_tau (E : n → ℝ) (A : Matrix n n ℂ) (t : ℝ) :
    ‖deriv (fun u : ℝ ↦ tau E u A) t‖ = ‖commutator E A‖ := by
  rw [deriv_tau, norm_tau_derivative]

/-- Genuine global mean-value estimate, proved from the actual derivative. -/
theorem norm_tau_sub_le_commutator (E : n → ℝ) (A : Matrix n n ℂ) (s t : ℝ) :
    ‖tau E t A - tau E s A‖ ≤ ‖commutator E A‖ * |t - s| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (𝕜 := ℝ) (s := Set.univ) (f := fun u ↦ tau E u A)
    (f' := fun u ↦ Complex.I • tau E u (commutator E A))
    (C := ‖commutator E A‖)
    (fun u _ ↦ (hasDerivAt_tau E A u).hasDerivWithinAt)
    (fun u _ ↦ (norm_tau_derivative E A u).le) convex_univ
    (Set.mem_univ s) (Set.mem_univ t)
  simpa only [Real.norm_eq_abs] using h

/-- Source Eq. (9), first branch from actual unitary norm invariance. -/
lemma norm_tau_difference_le_two_norm (E : n → ℝ) (A : Matrix n n ℂ) (t : ℝ) :
    ‖tau E t A - tau E (-t) A‖ ≤ 2 * ‖A‖ := by
  calc
    ‖tau E t A - tau E (-t) A‖ ≤ ‖tau E t A‖ + ‖tau E (-t) A‖ := norm_sub_le _ _
    _ = 2 * ‖A‖ := by rw [norm_tau, norm_tau]; ring

/-- Source Eq. (9), commutator branch from the genuine mean-value estimate. -/
lemma norm_tau_difference_le_commutator (E : n → ℝ) (A : Matrix n n ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖tau E t A - tau E (-t) A‖ ≤ 2 * t * ‖commutator E A‖ := by
  have h := norm_tau_sub_le_commutator E A (-t) t
  rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (mul_nonneg (by norm_num) ht)] at h
  nlinarith

/-- The complete source real-time difference bound, with no assumed dynamics
or Lipschitz premise, for all finite diagonal real energies and complex A. -/
theorem norm_tau_difference_le_min (E : n → ℝ) (A : Matrix n n ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖tau E t A - tau E (-t) A‖ ≤ min (2 * ‖A‖) (2 * t * ‖commutator E A‖) :=
  le_min (norm_tau_difference_le_two_norm E A t) (norm_tau_difference_le_commutator E A ht)

end
end C113.ThermalDynamics
