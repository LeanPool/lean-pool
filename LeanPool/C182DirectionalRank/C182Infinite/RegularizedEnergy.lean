/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Infinite.NormalizedLimit
public import LeanPool.C182DirectionalRank.C182Infinite.ScalarLog

/-! # Regularized Energy -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology ENNReal NNReal InnerProductSpace InnerProduct CStarAlgebra

namespace C182Infinite

open C182Aperture C182Ratio C182TriadOp

section Energy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {I : Type*}
variable (e : HilbertBasis I ℂ H)

theorem hsEnergy_summable {T : End H} (hT : hsEnergy e T ≠ ⊤) :
    Summable (fun i => ‖T (e i)‖^2) := by
  let f (i : I) : ℝ≥0 := ⟨‖T (e i)‖^2,sq_nonneg _⟩
  apply (NNReal.summable_coe (f := f)).mpr
  apply ENNReal.tsum_coe_ne_top_iff_summable.mp
  have heq (i : I) : (f i : ℝ≥0∞) = ENNReal.ofReal (‖T (e i)‖^2) :=
    (show ENNReal.ofReal ((f i : ℝ≥0) : ℝ) = (f i : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal).symm
  simp_rw [heq]
  exact hT

/-- Square-summable family of images of the basis vectors under `T`. -/
def hsVector (T : End H) (hT : hsEnergy e T ≠ ⊤) : lp (fun _ : I => H) 2 :=
  ⟨fun i => T (e i), memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hsEnergy_summable e hT)⟩

theorem norm_hsVector_sq {T : End H} (hT : hsEnergy e T ≠ ⊤) :
    ‖hsVector e T hT‖^2 = (hsEnergy e T).toReal := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (hsVector e T hT)
  rw [hsEnergy_summable_toReal e _ (hsEnergy_summable e hT),ENNReal.toReal_ofReal
    (tsum_nonneg fun _ => sq_nonneg _)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at h
  exact h

theorem hsEnergy_sub_ne_top (T U : End H) (hT : hsEnergy e T ≠ ⊤)
    (hU : hsEnergy e U ≠ ⊤) : hsEnergy e (T-U) ≠ ⊤ := by
  rw [sub_eq_add_neg]
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hT,
      ENNReal.mul_ne_top (by norm_num) (by rwa [hsEnergy_neg])⟩)
    (hsEnergy_add_le e T (-U))

/-- Continuity of the actual basis energy under HS convergence, via the
ordinary ℓ² norm, not a presumed infinite trace operator. -/
theorem HSConverges.toReal_energy {T : ℕ → End H} {A : End H} (h : HSConverges e T A)
    (hT : ∀ n, hsEnergy e (T n) ≠ ⊤) (hA : hsEnergy e A ≠ ⊤) :
    Tendsto (fun n => (hsEnergy e (T n)).toReal) atTop (𝓝 (hsEnergy e A).toReal) := by
  let u (n : ℕ) := hsVector e (T n) (hT n)
  let v := hsVector e A hA
  have hvec (n : ℕ) : u n - v = hsVector e (T n-A) (hsEnergy_sub_ne_top e _ _ (hT n) hA) := by
    apply Subtype.ext
    exact lp.coeFn_sub (u n) v
  have ht : Tendsto (fun n => (hsEnergy e (T n-A)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (x := 0) (by simp)).tendsto.comp h
  have hv : Tendsto u atTop (𝓝 v) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hu := Real.continuous_sqrt.continuousAt.tendsto.comp ht
    have heq (n : ℕ) : Real.sqrt (hsEnergy e (T n-A)).toReal = ‖u n-v‖ := by
      rw [hvec,← norm_hsVector_sq e,Real.sqrt_sq (norm_nonneg _)]
    simpa only [Function.comp_def,Real.sqrt_zero,heq] using hu
  simpa only [u,v,norm_hsVector_sq] using hv.norm.pow 2

end Energy

section Physical

variable {d : ℕ} (a : TriadExteriorData d) (θ : ℝ)
variable {I : Type*} (e : HilbertBasis I ℂ a.Mode)

/-- Multiplication by this exact whitening offset defines a genuine operator.
Squaring its basis energy is the nonnegative regularized trace form. -/
def logWeight {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : End H) : End H := cfc (fun x => Real.sqrt (logReg x)) B * (B-1)

/-- The trace quantity obtained as the squared Hilbert–Schmidt norm of the log weight. -/
def regularizedTrace {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis I ℂ H) (B : End H) : ℝ :=
  (hsEnergy b (logWeight B)).toReal

theorem logWeight_finite {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis I ℂ H) (B : End H)
    (h : hsEnergy b (B - 1) ≠ ⊤) : hsEnergy b (logWeight B) ≠ ⊤ :=
  hsEnergy_mul_left_finite b _ _ h

theorem actualNormalized_hs_finite : hsEnergy e (a.actualNormalized θ-1) ≠ ⊤ :=
  normalized_minus_one_hs_finite e a.marks _ (a.covariance_nonneg θ)
    (a.covariance_norm_lt_one θ) (covEnergy_finite a θ e)

theorem native_finiteCov_hs_finite (m : ℕ) : hsEnergy e (finiteCov a θ m) ≠ ⊤ := by
  have h := (covariance_difference_summable a θ e m).tsum_ofReal_ne_top
  have h' := covEnergy_finite a θ e
  have heq : finiteCov a θ m = (finiteCov a θ m-a.covariance θ)+a.covariance θ :=
    (sub_add_cancel _ _).symm
  conv_lhs => rw [heq]
  apply ne_top_of_le_ne_top _ (hsEnergy_add_le e _ _)
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) h,
    ENNReal.mul_ne_top (by norm_num) h'⟩

theorem native_finiteNormalized_hs_finite (m : ℕ) :
    hsEnergy e (finiteNormalized a θ m-1) ≠ ⊤ :=
  normalized_minus_one_hs_finite e a.marks _ (finiteCov_nonneg a θ m)
    ((native_finiteCov_norm_bound a θ m).trans_lt (native_q_lt_one a θ))
    (native_finiteCov_hs_finite a θ e m)

theorem native_logWeight_hs_tendsto :
    HSConverges e (fun m => logWeight (finiteNormalized a θ m))
      (logWeight (a.actualNormalized θ)) := by
  have hz := native_normalized_hs_tendsto a θ e
  have hb : Tendsto (finiteNormalized a θ) atTop (𝓝 (a.actualNormalized θ)) := by
    simpa only [sub_add_cancel] using (hz.opNorm e).add
      (tendsto_const_nhds (x := (1 : End a.Mode)))
  let f (x : ℝ) := Real.sqrt (logReg x)
  have hf : ContinuousOn f (Set.Icc (1-‖a.aperture θ‖^2) (1-‖a.aperture θ‖^2)⁻¹) :=
    fun x hx => (Real.continuous_sqrt.continuousAt.comp
      (logReg_continuousAt ((sub_pos.mpr (native_q_lt_one a θ)).trans_le hx.1))).continuousWithinAt
  have hm (m : ℕ) : IsSelfAdjoint (finiteNormalized a θ m) :=
    (a.marks.normalizedGram_strict _ (finiteCov_nonneg a θ m)
      ((native_finiteCov_norm_bound a θ m).trans_lt (native_q_lt_one a θ))).isSelfAdjoint
  have ho : IsSelfAdjoint (a.actualNormalized θ) :=
    (a.marks.normalizedGram_strict _ (a.covariance_nonneg θ) (a.covariance_norm_lt_one
        θ)).isSelfAdjoint
  have hc := hb.cfc isCompact_Icc f (Eventually.of_forall (native_normalized_spectrum a θ))
    (Eventually.of_forall hm) (native_actualNormalized_spectrum a θ) ho hf
  exact hz.mul_left e hc (actualNormalized_hs_finite a θ e)

theorem native_regularizedTrace_tendsto :
    Tendsto (fun m => regularizedTrace e (finiteNormalized a θ m)) atTop
      (𝓝 (regularizedTrace e (a.actualNormalized θ))) :=
  (native_logWeight_hs_tendsto a θ e).toReal_energy e
    (fun m => logWeight_finite e _ (native_finiteNormalized_hs_finite a θ e m))
    (logWeight_finite e _ (actualNormalized_hs_finite a θ e))

end Physical

end C182Infinite
