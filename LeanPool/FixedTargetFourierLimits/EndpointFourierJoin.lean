/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.PhysicalEndpointLaw
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Tactic

/-! Endpoint Fourier Join for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Matrix Finset
open C153.FiniteSampleCH C153.PhysicalEndpointLaw
namespace C153.EndpointFourierJoin
open scoped Norms.Operator
/-- The local operator-norm ring structure on finite complex matrices. -/
local instance localMatrixNormedRing (q : ℕ) : NormedRing (Matrix (Fin q) (Fin q) ℂ) :=
  Matrix.linftyOpNormedRing
/-- The local complex algebra structure with the matrix operator norm. -/
local instance localMatrixNormedAlgebra (q : ℕ) : NormedAlgebra ℂ (Matrix (Fin q) (Fin q) ℂ) :=
  Matrix.linftyOpNormedAlgebra

private theorem scalar_exp_matrix {q : ℕ} (c : ℂ) :
    NormedSpace.exp (c • (1 : Matrix (Fin q) (Fin q) ℂ)) =
      Complex.exp c • (1 : Matrix (Fin q) (Fin q) ℂ) := by
  rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal, Matrix.smul_one_eq_diagonal]
  congr 1
  funext i
  simp only [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]

/-- The matrix-exponential half of the Poissonized physical endpoint identity. -/
theorem tilted_exp_uniformization {q R : ℕ} (m : Model q R)
    (z : ℂ) (Ω : ℝ) (hΩ : 0 < Ω) :
    NormedSpace.exp (m.tilted z) =
      Complex.exp (-(Ω : ℂ)) •
        NormedSpace.exp ((Ω : ℂ) •
          ((1 : Matrix (Fin q) (Fin q) ℂ) +
            (Ω⁻¹ : ℂ) • m.tilted z)) := by
  let P : Matrix (Fin q) (Fin q) ℂ :=
    1 + (Ω⁻¹ : ℂ) • m.tilted z
  let A : Matrix (Fin q) (Fin q) ℂ := (Ω : ℂ) • P
  let B : Matrix (Fin q) (Fin q) ℂ := (-(Ω : ℂ)) • 1
  have hΩc : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ.ne'
  have hdecomp : m.tilted z = A + B := by
    ext i j
    simp only [A, B, P, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst j
      simp only
      field_simp
      ring
    · simp only [ite_eq_right hij]
      field_simp
      ring
  have hcomm : Commute A B :=
    ((Commute.one_right P).smul_left (Ω : ℂ)).smul_right (-(Ω : ℂ))
  calc
    NormedSpace.exp (m.tilted z) = NormedSpace.exp (A + B) := by rw [hdecomp]
    _ = NormedSpace.exp A * NormedSpace.exp B := Matrix.exp_add_of_commute A B hcomm
    _ = Complex.exp (-(Ω : ℂ)) • NormedSpace.exp A := by
      rw [show B = (-(Ω : ℂ)) • (1 : Matrix (Fin q) (Fin q) ℂ) from rfl,
        scalar_exp_matrix]
      rw [Matrix.mul_smul, Matrix.mul_one]
    _ = _ := rfl

/-- The Fourier-tilted one-tick matrix at uniformization rate `Ω`. -/
def uniformizedMatrix {q R : ℕ} (m : Model q R) (z : ℂ) (Ω : ℝ) :
    Matrix (Fin q) (Fin q) ℂ :=
  1 + (Ω⁻¹ : ℂ) • m.tilted z

/-- The physical observation is a continuous linear functional, so it commutes
with the actual matrix-exponential series. -/
theorem visible_exp_series {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ)
    (π : Fin q → ℂ) :
    visible (NormedSpace.exp A) π =
      ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) * visible (A ^ k) π := by
  let V : Matrix (Fin q) (Fin q) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => visible M π
      map_add' := fun M N => visible_add M N π
      map_smul' := by
        intro c M
        simp only [RingHom.id_apply, visible_smul, smul_eq_mul] }
  let VC : Matrix (Fin q) (Fin q) ℂ →L[ℂ] ℂ := V.toContinuousLinearMap
  have hs : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) :=
    NormedSpace.expSeries_summable' A
  rw [NormedSpace.exp_eq_tsum ℂ]
  change VC (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k) = _
  rw [VC.map_tsum hs]
  congr 1
  funext k
  change visible (((k.factorial : ℂ)⁻¹) • A ^ k) π = _
  exact visible_smul _ _ _

/-- The endpoint is the Poisson-series image of the uniformized matrix.
This theorem identifies the analytic series but does not yet identify the
Fourier transform of the constructed PMF. -/
theorem endpoint_uniformization_series {q R : ℕ} (m : Model q R)
    (z : ℂ) (Ω : ℝ) (hΩ : 0 < Ω) :
    m.endpoint z 1 = Complex.exp (-(Ω : ℂ)) *
      (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) *
        visible (((Ω : ℂ) • uniformizedMatrix m z Ω) ^ k)
          (fun b => (m.preparation b : ℂ))) := by
  let π : Fin q → ℂ := fun b => (m.preparation b : ℂ)
  let A : Matrix (Fin q) (Fin q) ℂ := (Ω : ℂ) • uniformizedMatrix m z Ω
  calc
    m.endpoint z 1 = visible (NormedSpace.exp (m.tilted z)) π := by
      simp [Model.endpoint, π]
    _ = Complex.exp (-(Ω : ℂ)) * visible (NormedSpace.exp A) π := by
      rw [tilted_exp_uniformization m z Ω hΩ]
      exact visible_smul _ _ _
    _ = _ := by rw [visible_exp_series]

/-- The exact Poisson-weighted matrix-power series for the physical endpoint. -/
theorem endpoint_poisson_matrix_series {q R : ℕ} (m : Model q R)
    (z : ℂ) (Ω : ℝ) (hΩ : 0 < Ω) :
    m.endpoint z 1 = Complex.exp (-(Ω : ℂ)) *
      (∑' k : ℕ, ((Ω : ℂ) ^ k / (k.factorial : ℂ)) *
        visible ((uniformizedMatrix m z Ω) ^ k)
          (fun b => (m.preparation b : ℂ))) := by
  rw [endpoint_uniformization_series m z Ω hΩ]
  congr 1
  apply tsum_congr
  intro k
  rw [smul_pow, visible_smul]
  ring

/-- The Fourier average of the genuine one-step kernel over the physical
initial preparation is the visible uniformized matrix. -/
theorem initial_step_fourier {q R : ℕ} (m : Model q R)
    (z : ℂ) (Ω : ℝ) (hΩ : 0 < Ω)
    (hΩb : ∀ b : Fin q, m.exitRate b ≤ Ω) :
    (∑ a : Fin q, ∑ b : Fin q,
      (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        (((stepPMF m Ω hΩ hΩb b (a,r)).toReal : ℝ) : ℂ) * z ^ r) *
        (((initialPMF m b).toReal : ℝ) : ℂ)) =
    visible (uniformizedMatrix m z Ω)
      (fun b => (m.preparation b : ℂ)) := by
  simp_rw [stepPMF_fourier m Ω hΩ hΩb]
  simp_rw [initialPMF_apply, ENNReal.toReal_ofReal (m.preparation_nonneg _)]
  rfl

end C153.EndpointFourierJoin
