/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41SortedOutputLog

/-! C149/C003-B native DRE41: quantitative fixed-frame scale comparison for
its literal crossed-capped output model. No physical output or optimizer claim. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE41.ModelScale
open C149.DRE41.InputSandwich C149.DRE41.NoisyOutputOrder
open C149.DRE41.PhysicalWitness C149.DRE41.PhysicalOutputLog
open C149.DRE41.SortedOutputLog

variable {H J J₀ J₁ : Type*}
variable [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
variable [Fintype J₀] [DecidableEq J₀] [Fintype J₁] [DecidableEq J₁]

/-- A finite bound, including the empty-family value zero. -/
def rateBound (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) : ℝ :=
  (∑ j, |γ₀ j|) + ∑ j, |γ₁ j|

omit [DecidableEq J₀] [DecidableEq J₁] in
theorem rateBound_nonneg (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) :
    0 ≤ rateBound γ₀ γ₁ :=
  add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)

omit [DecidableEq J₀] [DecidableEq J₁] in
theorem rateBound_left (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (j : J₀) :
    |γ₀ j| ≤ rateBound γ₀ γ₁ := by
  exact (Finset.single_le_sum (fun i _ => abs_nonneg (γ₀ i))
    (Finset.mem_univ j)).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))

omit [DecidableEq J₀] [DecidableEq J₁] in
theorem rateBound_right (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (j : J₁) :
    |γ₁ j| ≤ rateBound γ₀ γ₁ := by
  exact (Finset.single_le_sum (fun i _ => abs_nonneg (γ₁ i))
    (Finset.mem_univ j)).trans (le_add_of_nonneg_left
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))

/-- The scalar cap is 1-Lipschitz even at a cap crossing or a zero rate. -/
theorem cap_scale_lipschitz (h γ b : ℝ) :
    |min (h*γ) b-min γ b| ≤ |γ| * |h-1| := by
  have hc := abs_min_sub_min_le_max (h*γ) b γ b
  have he : h*γ-γ = γ*(h-1) := by ring
  simpa only [sub_self, abs_zero, he, abs_mul,
    max_eq_left (mul_nonneg (abs_nonneg γ) (abs_nonneg (h-1)))] using hc

/-- Scalar exponentials are comparable at the exact time-dependent scale. -/
theorem capped_exp_scale_bounds {T R γ h b : ℝ}
    (hT : 0 ≤ T) (hR : |γ| ≤ R) :
    Real.exp (-(T*R*|h-1|))*Real.exp (-T*min γ b) ≤
      Real.exp (-T*min (h*γ) b) ∧
    Real.exp (-T*min (h*γ) b) ≤
      Real.exp (T*R*|h-1|)*Real.exp (-T*min γ b) := by
  have hd := (cap_scale_lipschitz h γ b).trans
    (mul_le_mul_of_nonneg_right hR (abs_nonneg (h-1)))
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  constructor
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hu hT]
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hl hT]

omit [Fintype H] [DecidableEq H] in
private theorem frame_diagonal_mono (U : Matrix H J ℂ) {d e : J → ℝ}
    (h : ∀ j, d j ≤ e j) :
    U*Matrix.diagonal (fun j => (d j : ℂ))*Uᴴ ≤
      U*Matrix.diagonal (fun j => (e j : ℂ))*Uᴴ := by
  have hD : (Matrix.diagonal fun j => ((e j-d j : ℝ) : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j =>
      (Complex.zero_le_real).mpr (sub_nonneg.mpr (h j))
  have hd : Matrix.diagonal (fun j => ((e j-d j : ℝ) : ℂ)) =
      Matrix.diagonal (fun j => (e j : ℂ))-
        Matrix.diagonal (fun j => (d j : ℂ)) := by
    ext i j
    by_cases hij : i=j <;> simp [Matrix.diagonal, hij]
  rw [hd] at hD
  change (U*Matrix.diagonal (fun j => (e j : ℂ))*Uᴴ-
    U*Matrix.diagonal (fun j => (d j : ℂ))*Uᴴ).PosSemidef
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using hD.mul_mul_conjTranspose_same U

omit [Fintype J] in
private theorem diagonal_real_scale (r : ℝ) (d : J → ℝ) :
    Matrix.diagonal (fun j => ((r*d j : ℝ) : ℂ)) =
      r • Matrix.diagonal (fun j => (d j : ℂ)) := by
  ext i j
  by_cases hij : i=j <;> simp [Matrix.diagonal, hij]

/-- Lift pointwise exponential order in the original isometry, retaining the
PSD orthogonal complement with its literal coefficient one. -/
theorem diagonalModel_scale_bounds (U : Matrix H J ℂ) (hU : Uᴴ * U = 1)
    (d e : J → ℝ) {l u : ℝ} (hl : l ≤ 1) (hu : 1 ≤ u)
    (hlo : ∀ j, l * d j ≤ e j) (hhi : ∀ j, e j ≤ u * d j) :
    l • diagonalModel U (Matrix.diagonal fun j => (d j : ℂ)) ≤
      diagonalModel U (Matrix.diagonal fun j => (e j : ℂ)) ∧
    diagonalModel U (Matrix.diagonal fun j => (e j : ℂ)) ≤
      u • diagonalModel U (Matrix.diagonal fun j => (d j : ℂ)) := by
  have hR := complement_posSemidef U hU
  have hlow := frame_diagonal_mono U hlo
  have hhigh := frame_diagonal_mono U hhi
  rw [diagonal_real_scale] at hlow hhigh
  constructor
  · have hcomp : l • complement U ≤ complement U := by
      simpa only [one_smul] using real_scalar_mono hR hl
    simpa only [diagonalModel, smul_add, Matrix.mul_smul, Matrix.smul_mul] using
      add_le_add hlow hcomp
  · have hcomp : complement U ≤ u • complement U := by
      simpa only [one_smul] using real_scalar_mono hR hu
    simpa only [diagonalModel, smul_add, Matrix.mul_smul, Matrix.smul_mul] using
      add_le_add hhigh hcomp

/-- One literal capped helper model is exponentially comparable under a rate
scale; no generator eigenbasis is selected or varied. -/
theorem capped_helper_scale_order (U : Matrix H J ℂ) (hU : Uᴴ * U = 1)
    (γ : J → ℝ) {T R h b : ℝ} (hT : 0 ≤ T) (hR0 : 0 ≤ R)
    (hR : ∀ j, |γ j| ≤ R) :
    Real.exp (-(T*R*|h-1|)) •
        diagonalModel U (Matrix.diagonal fun j => (Real.exp (-T*min (γ j) b) : ℂ)) ≤
      diagonalModel U (Matrix.diagonal fun j => (Real.exp (-T*min (h*γ j) b) : ℂ)) ∧
    diagonalModel U (Matrix.diagonal fun j => (Real.exp (-T*min (h*γ j) b) : ℂ)) ≤
      Real.exp (T*R*|h-1|) •
        diagonalModel U (Matrix.diagonal fun j => (Real.exp (-T*min (γ j) b) : ℂ)) := by
  have hd : 0 ≤ T*R*|h-1| := mul_nonneg (mul_nonneg hT hR0) (abs_nonneg _)
  exact diagonalModel_scale_bounds U hU _ _
    (Real.exp_le_one_iff.mpr (by linarith))
    (Real.one_le_exp_iff.mpr hd)
    (fun j => (capped_exp_scale_bounds hT (hR j)).1)
    (fun j => (capped_exp_scale_bounds hT (hR j)).2)

/-- Literal two-label crossed caps remain beta/alpha while both raw families
are multiplied by h. This holds for every real h and nonnegative time, even
with tied or zero rates, empty active frames and equal caps. -/
theorem cappedOutputModel_scale_order
    (V : Matrix (Fin 2) (Fin 2) ℂ)
    (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (α β h T : ℝ) (hT : 0 ≤ T) :
    let d := T*rateBound γ₀ γ₁*|h-1|
    let B := cappedOutputModel V U₀ U₁ γ₀ γ₁ α β T
    let N := cappedOutputModel V U₀ U₁ (fun j => h*γ₀ j) (fun j => h*γ₁ j) α β T
    Real.exp (-d) • B ≤ N ∧ N ≤ Real.exp d • B := by
  dsimp only
  have h₀ := capped_helper_scale_order U₀ hU₀ γ₀ hT
    (rateBound_nonneg γ₀ γ₁) (rateBound_left γ₀ γ₁) (h:=h) (b:=β)
  have h₁ := capped_helper_scale_order U₁ hU₁ γ₁ hT
    (rateBound_nonneg γ₀ γ₁) (rateBound_right γ₀ γ₁) (h:=h) (b:=α)
  have hlo := matrix_congruence_mono (block_mono h₀.1 h₁.1) (frame V)
  have hhi := matrix_congruence_mono (block_mono h₀.2 h₁.2) (frame V)
  simp only [block_smul, Matrix.mul_smul, Matrix.smul_mul] at hlo hhi
  exact ⟨hlo,hhi⟩

/-- Noncommuting CFC logs inherit the quantitative error; the fixed frame
comparison avoids continuity assumptions on any chosen eigenvectors. -/
theorem cappedOutputModel_scale_log_error [Nonempty H]
    (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : IsUnit V)
    (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (α β h T : ℝ) (hT : 0 ≤ T) :
    ‖CFC.log (cappedOutputModel V U₀ U₁
        (fun j => h*γ₀ j) (fun j => h*γ₁ j) α β T) -
      CFC.log (cappedOutputModel V U₀ U₁ γ₀ γ₁ α β T)‖ ≤
      2*(T*rateBound γ₀ γ₁*|h-1|) := by
  have hd : 0 ≤ T*rateBound γ₀ γ₁*|h-1| :=
    mul_nonneg (mul_nonneg hT (rateBound_nonneg γ₀ γ₁)) (abs_nonneg _)
  have ho := cappedOutputModel_scale_order V U₀ U₁ hU₀ hU₁ γ₀ γ₁ α β h T hT
  have hb := cappedOutputModel_posDef V hV U₀ U₁ hU₀ hU₁ γ₀ γ₁ α β T
  have he := log_error_of_order hb (Real.exp_pos _) (Real.exp_pos _) ho.1 ho.2
  simpa only [Real.log_exp, abs_neg, abs_of_nonneg hd, two_mul] using he

/-- No convergence rate on h is needed. In particular, T*|h(T)-1| need not
vanish: division by T cancels the time-dependent exponential order cost. -/
theorem cappedOutputModel_scaled_normalized_log_difference [Nonempty H]
    (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : IsUnit V)
    (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (α β : ℝ)
    (h : ℝ → ℝ) (hh : Tendsto h atTop (𝓝 1)) :
    Tendsto (fun T : ℝ => (-(T⁻¹)) •
      (CFC.log (cappedOutputModel V U₀ U₁
          (fun j => h T*γ₀ j) (fun j => h T*γ₁ j) α β T) -
        CFC.log (cappedOutputModel V U₀ U₁ γ₀ γ₁ α β T))) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hbound : ∀ᶠ T : ℝ in atTop,
      ‖(-(T⁻¹)) • (CFC.log (cappedOutputModel V U₀ U₁
          (fun j => h T*γ₀ j) (fun j => h T*γ₁ j) α β T) -
        CFC.log (cappedOutputModel V U₀ U₁ γ₀ γ₁ α β T))‖ ≤
      2*rateBound γ₀ γ₁*|h T-1| := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have he := cappedOutputModel_scale_log_error V hV U₀ U₁ hU₀ hU₁
      γ₀ γ₁ α β (h T) T hT.le
    have hs := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hT.le)
    rw [norm_smul]
    simp only [Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hT]
    convert hs using 1; field_simp
  have hz : Tendsto (fun T => 2*rateBound γ₀ γ₁*|h T-1|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, mul_zero] using
      ((hh.sub_const 1).abs.const_mul (2*rateBound γ₀ γ₁))
  simpa only [sub_zero] using
    squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) hbound hz

end C149.DRE41.ModelScale
