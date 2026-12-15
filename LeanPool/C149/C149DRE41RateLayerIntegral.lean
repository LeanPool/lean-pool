/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41OutputLog
public import LeanPool.C149.C149.DRE43FiniteRateLayer

/-!
Scalar finite-layer integral for the fixed inverse-dual rate operator.
The full sorted finite rate list may contain ties and zeros; the comparison
matrix is arbitrary. The only threshold exceptions are the finitely many rates.
This module does not identify the native two-label Y functional or physical
Umegaki limits.
-/

@[expose] public section



noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149.DRE41.RateLayerIntegral
open C003B.BlockGap C149.DRE43Completion C149.DRE43ThresholdSupport
variable {k : Type*} [Fintype k] [DecidableEq k]

/-- Strict source cutoff, retaining every vector whose rate exceeds t. -/
def strictRateProjection (rho : k → ℝ) (t : ℝ) : Matrix k k ℂ :=
  Matrix.diagonal fun i => if t < rho i then 1 else 0

/-- Selected columns give the ordinary spectral cutoff projector, including
empty and full selections. -/
theorem cutFrame_projector (E : Matrix.unitaryGroup k ℂ) (S : Finset k) :
    cutFrame E S * (cutFrame E S)ᴴ =
      (E : Matrix k k ℂ) *
        Matrix.diagonal (fun i => if i ∈ S then (1 : ℂ) else 0) *
        (E : Matrix k k ℂ)ᴴ := by
  ext i j
  calc
    _ = ∑ l ∈ S, (E : Matrix k k ℂ) i l * star ((E : Matrix k k ℂ) j l) := by
      simpa [cutFrame, Matrix.mul_apply, Matrix.conjTranspose_apply] using
        (Finset.sum_coe_sort S (fun l =>
          (E : Matrix k k ℂ) i l * star ((E : Matrix k k ℂ) j l)))
    _ = _ := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp [Matrix.diagonal, mul_ite, ite_mul]

lemma strictRateProjection_eq_cutFrame (rho : k → ℝ)
    (E : Matrix.unitaryGroup k ℂ) (t : ℝ) :
    (E : Matrix k k ℂ) * strictRateProjection rho t * (E : Matrix k k ℂ)ᴴ =
      cutFrame E (rateCut rho t) * (cutFrame E (rateCut rho t))ᴴ := by
  rw [cutFrame_projector]
  congr 2
  ext i j
  simp [strictRateProjection, rateCut]

variable {n : ℕ}

/-- Inclusive and strict flags agree away from the finite rate set. No
spectral separation or distinctness assumption is used. -/
theorem strictRateProjection_ae_eq_rateProjection (rho : Fin (n + 1) → ℝ) :
    strictRateProjection rho =ᵐ[volume] OutputLog.rateProjection rho := by
  have hne : ∀ᵐ t : ℝ, ∀ i : Fin (n+1), t ≠ rho i :=
    (ae_all_iff).2 fun i => volume.ae_ne (rho i)
  filter_upwards [hne] with t ht
  have hcut (i : Fin (n+1)) : (t < rho i) ↔ (t ≤ rho i) :=
    ⟨le_of_lt, fun h => lt_of_le_of_ne h (ht i)⟩
  ext i j
  simp only [strictRateProjection, OutputLog.rateProjection, hcut]

/-- Exact scalar trace of the full finite inverse-dual layer operator as the
literal positive-threshold integral. The interval is exactly 0..beta, including
beta=0; all repeated and zero rates and all comparison coherences are retained. -/
theorem rateLayer_trace_integral (rho : Fin (n + 1) → ℝ) (hmono : Antitone rho)
    (beta : ℝ) (hlo : ∀ i, 0 ≤ rho i) (hhi : ∀ i, rho i ≤ beta)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hV : IsUnit V) :
    rTr (R * OutputLog.rateLayerOperator rho E V) =
      ∫ t in 0..beta,
        rTr (R * C149.SpectralGapConcrete.gramSupportProjection
          ((Vᴴ)⁻¹ * ((E : Matrix _ _ ℂ) *
            strictRateProjection rho t * (E : Matrix _ _ ℂ)ᴴ))) := by
  have hexp : Monotone (fun i => Real.exp (-(1 : ℝ) * rho i)) := by
    intro i j hij
    apply Real.exp_le_exp.mpr
    have hh := hmono hij
    linarith
  obtain ⟨Q, hflags⟩ := C149.InverseDualFlags.ordered_inverse_dual_flags
    (fun i => Real.exp (-(1 : ℝ) * rho i)) hexp E V hV
  have hrate (t : ℝ) :
      C149.SpectralGapConcrete.gramSupportProjection
        ((Vᴴ)⁻¹ * ((E : Matrix _ _ ℂ) *
          OutputLog.rateProjection rho t * (E : Matrix _ _ ℂ)ᴴ)) =
      (Q : Matrix _ _ ℂ) * OutputLog.rateProjection rho t * (Q : Matrix _ _ ℂ)ᴴ := by
    simpa only [OutputLog.cutoffProjection_exp_eq_rateProjection rho 1 t (by norm_num)]
      using hflags (Real.exp (-(1 : ℝ) * t))
  rw [OutputLog.rateLayerOperator_eq_unitary rho hmono E Q V 1 (by norm_num) hflags]
  rw [← rate_input_integral rho Q R beta hlo hhi]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [strictRateProjection_ae_eq_rateProjection rho] with t ht _
  rw [ht, hrate, ← ht, strictRateProjection_eq_cutFrame]
  rfl

end C149.DRE41.RateLayerIntegral
