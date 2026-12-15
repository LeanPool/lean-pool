/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ResetDeviation
public import LeanPool.FiniteStrictKMSLocality.C113SchattenOne

/-! Actual source Gibbs-reset trace-distance decay and uniqueness. The genuine
Schatten-one contraction is derived in C113SchattenOne, not a premise here.
No diamond-norm, spatial, local-implementation or optimal mixing-rate claim. -/

@[expose] public section

noncomputable section
open Matrix
open scoped C113 ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace C113
variable {n k : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype k]

theorem gibbs_base_trace_norm_contraction (β : ℝ) (E d : n → ℝ)
    (L : k → Matrix n n ℂ) {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    SchattenOne.norm ((NormedSpace.exp ((t : ℂ) • gibbsResetBase β E d L a) :
      Matrix n n ℂ →L[ℂ] Matrix n n ℂ) X) ≤ SchattenOne.norm X := by
  rw [gibbsResetBase_actual_gksl β E d L ha]
  exact SchattenOne.gksl_contraction
    ((thermalCompletion_hermitian _ (jumpIntensity_hermitian L)).smul
      (by change star (a : ℂ) = (a : ℂ); exact Complex.conj_ofReal a)) _ ht hX

theorem gibbs_reset_trace_distance_decay (β : ℝ) (E d : n → ℝ)
    (L : k → Matrix n n ℂ)
    (hL : ∀ j, modularDiagonal (gibbsMass β E) * (L j)ᴴ =
      L j * modularDiagonal (gibbsMass β E)) {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) (htrace : Matrix.trace X = 1) :
    SchattenOne.norm ((NormedSpace.exp ((t : ℂ) • gibbsResetGenerator β E d L a) :
      Matrix n n ℂ →L[ℂ] Matrix n n ℂ) X - diagonalGibbs β E) ≤
      Real.exp (-a * t) * SchattenOne.norm (X - diagonalGibbs β E) := by
  rw [gibbs_reset_evolution_deviation β E d L hL t a X htrace,
    SchattenOne.norm_smul]
  have he : ‖(Real.exp (-a * t) : ℂ)‖ = Real.exp (-a * t) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (gibbs_base_trace_norm_contraction β E d L ht ha
      (hX.sub (diagonalGibbs_posDef β E).isHermitian)) (Real.exp_pos _).le

/-- The original DRE13 uniform state bound, on every actual density matrix. -/
theorem gibbs_reset_density_mixing_bound (β : ℝ) (E d : n → ℝ)
    (L : k → Matrix n n ℂ)
    (hL : ∀ j, modularDiagonal (gibbsMass β E) * (L j)ᴴ =
      L j * modularDiagonal (gibbsMass β E)) {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) (htrace : Matrix.trace X = 1) :
    SchattenOne.norm ((NormedSpace.exp ((t : ℂ) • gibbsResetGenerator β E d L a) :
      Matrix n n ℂ →L[ℂ] Matrix n n ℂ) X - diagonalGibbs β E) ≤ 2 * Real.exp (-a * t) := by
  have htwo : SchattenOne.norm (X - diagonalGibbs β E) ≤ 2 := by
    have h := SchattenOne.norm_sub_le_trace_add hX (diagonalGibbs_posDef β E).posSemidef
    rw [htrace, diagonalGibbs_trace] at h
    norm_num at h
    exact h
  have hc := gibbs_reset_trace_distance_decay β E d L hL ht ha hX.isHermitian htrace
  have hb := mul_le_mul_of_nonneg_left htwo (Real.exp_pos (-a * t)).le
  nlinarith

/-- Any normalized Hermitian state fixed by one positive-time channel is the
Gibbs target when the reset rate is positive. The desired uniqueness is derived. -/
theorem gibbs_reset_unique_fixed_state (β : ℝ) (E d : n → ℝ)
    (L : k → Matrix n n ℂ)
    (hL : ∀ j, modularDiagonal (gibbsMass β E) * (L j)ᴴ =
      L j * modularDiagonal (gibbsMass β E)) {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) (htrace : Matrix.trace X = 1)
    (hfixed : (NormedSpace.exp ((t : ℂ) • gibbsResetGenerator β E d L a) :
      Matrix n n ℂ →L[ℂ] Matrix n n ℂ) X = X) : X = diagonalGibbs β E := by
  have hc := gibbs_reset_trace_distance_decay β E d L hL ht.le ha.le hX htrace
  rw [hfixed] at hc
  have he : Real.exp (-a * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos ha ht])
  have hn := SchattenOne.norm_nonneg (X - diagonalGibbs β E)
  have hz : SchattenOne.norm (X - diagonalGibbs β E) = 0 := by nlinarith
  exact sub_eq_zero.mp ((SchattenOne.norm_eq_zero_iff _).mp hz)

/-- The source mixing-time gate, for every positive tolerance and a positive
reset rate. Nonnegative time is explicit, rather than assumed from a log of a
tolerance larger than two. -/
theorem gibbs_reset_mixing_time_bound (β : ℝ) (E d : n → ℝ)
    (L : k → Matrix n n ℂ)
    (hL : ∀ j, modularDiagonal (gibbsMass β E) * (L j)ᴴ =
      L j * modularDiagonal (gibbsMass β E)) {t a ε : ℝ}
    (ht : 0 ≤ t) (ha : 0 < a) (hε : 0 < ε)
    (hgate : Real.log (2 / ε) / a ≤ t)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) (htrace : Matrix.trace X = 1) :
    SchattenOne.norm ((NormedSpace.exp ((t : ℂ) • gibbsResetGenerator β E d L a) :
      Matrix n n ℂ →L[ℂ] Matrix n n ℂ) X - diagonalGibbs β E) ≤ ε := by
  have hl : Real.log (2 / ε) ≤ a*t := by
    have h := (div_le_iff₀ ha).mp hgate
    nlinarith
  have he := Real.exp_le_exp.mpr (neg_le_neg hl)
  have her : Real.exp (-Real.log (2 / ε)) = (2 / ε)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hε)]
  rw [her] at he
  have he' : Real.exp (-a * t) ≤ (2 / ε)⁻¹ := by simpa only [neg_mul] using he
  have he2 : 2 * Real.exp (-a * t) ≤ ε := by
    calc
      2 * Real.exp (-a * t) ≤ 2 * (2 / ε)⁻¹ := mul_le_mul_of_nonneg_left he' (by norm_num)
      _ = ε := by field_simp
  exact (gibbs_reset_density_mixing_bound β E d L hL ht ha.le hX htrace).trans he2

/-- Unit-strength normalization of the actual source generator by any positive
strength S. This is the actual operator exponential, not a time-renamed proxy. -/
theorem normalized_gibbs_reset_density_bound (β : ℝ) (E d : n → ℝ)
    (L : k → Matrix n n ℂ)
    (hL : ∀ j, modularDiagonal (gibbsMass β E) * (L j)ᴴ =
      L j * modularDiagonal (gibbsMass β E)) {t a S : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hS : 0 < S)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) (htrace : Matrix.trace X = 1) :
    SchattenOne.norm ((NormedSpace.exp ((t : ℂ) •
      ((S⁻¹ : ℝ) : ℂ) • gibbsResetGenerator β E d L a) :
      Matrix n n ℂ →L[ℂ] Matrix n n ℂ) X - diagonalGibbs β E) ≤
      2 * Real.exp (-a*(t / S)) := by
  have hs : (t : ℂ) • ((S⁻¹ : ℝ) : ℂ) • gibbsResetGenerator β E d L a =
      ((t / S : ℝ) : ℂ) • gibbsResetGenerator β E d L a := by
    simp [smul_smul, div_eq_mul_inv]
  rw [hs]
  exact gibbs_reset_density_mixing_bound β E d L hL (div_nonneg ht hS.le) ha hX htrace

/-- The normalized source time gate S/a log(2/epsilon). -/
theorem normalized_gibbs_reset_mixing_time_bound (β : ℝ) (E d : n → ℝ)
    (L : k → Matrix n n ℂ)
    (hL : ∀ j, modularDiagonal (gibbsMass β E) * (L j)ᴴ =
      L j * modularDiagonal (gibbsMass β E)) {t a S ε : ℝ}
    (ht : 0 ≤ t) (ha : 0 < a) (hS : 0 < S) (hε : 0 < ε)
    (hgate : (S / a) * Real.log (2 / ε) ≤ t)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) (htrace : Matrix.trace X = 1) :
    SchattenOne.norm ((NormedSpace.exp ((t : ℂ) •
      ((S⁻¹ : ℝ) : ℂ) • gibbsResetGenerator β E d L a) :
      Matrix n n ℂ →L[ℂ] Matrix n n ℂ) X - diagonalGibbs β E) ≤ ε := by
  have hs : (t : ℂ) • ((S⁻¹ : ℝ) : ℂ) • gibbsResetGenerator β E d L a =
      ((t / S : ℝ) : ℂ) • gibbsResetGenerator β E d L a := by
    simp [smul_smul, div_eq_mul_inv]
  rw [hs]
  have hg : Real.log (2 / ε) / a ≤ t / S := by
    apply (le_div_iff₀ hS).mpr
    convert hgate using 1
    ring
  exact gibbs_reset_mixing_time_bound β E d L hL (div_nonneg ht hS.le) ha hε hg hX htrace

end C113
