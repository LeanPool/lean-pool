/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Modified for Lean Pool from the cutoff-rigidity elliptic regularity development.

module

public import LeanPool.CutoffRigidity.EllipticRegularity.WeakDerivative
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
import LeanPool.CutoffRigidity.RealL2Identities
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-! # Mollification in `L²(E)` compatible with weak derivatives

`mol ε f = k_ε ⋆ f` with `k_ε` the normalized Mathlib bump supported in `B(0,ε)`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff Convolution

namespace CutoffRigidity.Riemann.Diff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The bump function of radii `ε/2`, `ε`. -/
noncomputable def molBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : E) :=
  ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩

/-- Mollification `k_ε ⋆ f` (`∫ k_ε(y) f(x - y) dy`). -/
noncomputable def mol (ε : ℝ) (hε : 0 < ε) (f : E → ℝ) : E → ℝ :=
  (molBump ε hε : ContDiffBump (0 : E)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

/-- The normalized kernel. -/
noncomputable abbrev molK (ε : ℝ) (hε : 0 < ε) : E → ℝ :=
  (molBump ε hε : ContDiffBump (0 : E)).normed volume

theorem molK_contDiff (ε : ℝ) (hε : 0 < ε) : ContDiff ℝ ∞ (molK ε hε : E → ℝ) :=
  (molBump ε hε : ContDiffBump (0 : E)).contDiff_normed

theorem molK_compact (ε : ℝ) (hε : 0 < ε) : HasCompactSupport (molK ε hε : E → ℝ) :=
  (molBump ε hε : ContDiffBump (0 : E)).hasCompactSupport_normed

theorem molK_norm_lt (ε : ℝ) (hε : 0 < ε) {y : E} (hy : molK ε hε y ≠ 0) : ‖y‖ < ε := by
  have hs : y ∈ Function.support (molK ε hε : E → ℝ) := hy
  rw [(molBump ε hε : ContDiffBump (0 : E)).support_normed_eq] at hs
  have h : (molBump ε hε : ContDiffBump (0 : E)).rOut = ε := rfl
  simpa only [Metric.mem_ball, dist_zero_right, h] using hs

theorem mol_eq_integral (ε : ℝ) (hε : 0 < ε) (f : E → ℝ) (x : E) :
    mol ε hε f x = ∫ y, molK ε hε (x - y) * f y := by
  simp only [mol, molK, convolution_lsmul_swap, smul_eq_mul]

theorem mol_eq_integral' (ε : ℝ) (hε : 0 < ε) (f : E → ℝ) (x : E) :
    mol ε hε f x = ∫ y, molK ε hε y * f (x - y) := by
  simp only [mol, molK, convolution_lsmul, smul_eq_mul]

theorem mol_contDiff (ε : ℝ) (hε : 0 < ε) {f : E → ℝ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (mol ε hε f) :=
  (molK_compact ε hε).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (molK_contDiff ε hε) hf

/-- `mol ε f` vanishes outside `B(0,R+ε)` if `f` vanishes a.e. outside `B(0,R)`. -/
theorem mol_eq_zero_of_norm_gt (ε : ℝ) (hε : 0 < ε) {f : E → ℝ} (R : ℝ)
    (hf : ∀ᵐ x ∂(volume : Measure E), R < ‖x‖ → f x = 0) {x : E} (hx : R + ε < ‖x‖) :
    mol ε hε f x = 0 := by
  rw [mol_eq_integral']
  apply integral_eq_zero_of_ae
  have h1 : ∀ᵐ y ∂(volume : Measure E), R < ‖x - y‖ → f (x - y) = 0 :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hf
  filter_upwards [h1] with y hy
  by_cases hk : molK ε hε y = 0
  · simp [hk]
  · have h2 := molK_norm_lt ε hε hk
    have : R < ‖x - y‖ := by
      have := norm_sub_norm_le x y
      linarith
    simp [hy this]

theorem mol_hasCompactSupport (ε : ℝ) (hε : 0 < ε) {f : E → ℝ} (R : ℝ)
    (hf : ∀ᵐ x ∂(volume : Measure E), R < ‖x‖ → f x = 0) : HasCompactSupport (mol ε hε f) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (R + ε)) fun x hx => ?_
  apply mol_eq_zero_of_norm_gt ε hε R hf
  simpa [mem_closedBall_zero_iff] using hx

/-- Mollification commutes with weak derivatives (global). -/
theorem fderiv_mol (ε : ℝ) (hε : 0 < ε) {v : E} {f w : E → ℝ}
    (h : HasWDeriv Set.univ v f w) (x : E) :
    fderiv ℝ (mol ε hε f) x v = mol ε hε w x := by
  have hloc : LocallyIntegrable f volume := by
    simpa [locallyIntegrableOn_univ] using h.1
  have hk1 : ContDiff ℝ 1 (molK ε hε : E → ℝ) :=
    (molK_contDiff ε hε).of_le (by exact_mod_cast le_top)
  have hd := (molK_compact ε hε).hasFDerivAt_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ).flip hloc hk1 x
  have hm : mol ε hε f = f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (molK ε hε) :=
    (convolution_flip _).symm
  rw [hm, hd.fderiv, convolution_precompR_apply _ hloc ((molK_compact ε hε).fderiv ℝ)
    ((molK_contDiff ε hε).continuous_fderiv (by simp))]
  -- test function `y ↦ k (x - y)`
  have hφd : ∀ y, HasFDerivAt (fun y => molK ε hε (x - y)) (-(fderiv ℝ (molK ε hε) (x - y))) y := by
    intro y
    have h1 : HasFDerivAt (fun y : E => x - y) (-(ContinuousLinearMap.id ℝ E)) y :=
      (hasFDerivAt_const x y).sub (hasFDerivAt_id y) |>.congr_fderiv (by simp)
    have h2 := ((molK_contDiff ε hε).differentiable (by simp)).differentiableAt.hasFDerivAt
      (x := x - y)
    exact (h2.comp y h1).congr_fderiv (by ext; simp)
  have htest : IsTest Set.univ (fun y => molK ε hε (x - y)) := by
    refine ⟨(molK_contDiff ε hε).comp (contDiff_const.sub contDiff_id), ?_, by simp⟩
    have := (molK_compact ε hε).comp_homeomorph ((Homeomorph.neg E).trans (Homeomorph.addLeft x))
    simpa [Function.comp_def, sub_eq_add_neg, add_comm] using this
  have hw := h.2.2 _ htest
  have hpd : ∀ y, pd v (fun y => molK ε hε (x - y)) y = -(fderiv ℝ (molK ε hε) (x - y) v) := by
    intro y; simp [pd, (hφd y).fderiv]
  simp only [hpd, mul_neg, integral_neg, neg_inj] at hw
  rw [mol_eq_integral]
  simp only [convolution_def, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul]
  calc _ = ∫ a, f a * (fderiv ℝ (molK ε hε) (x - a)) v := by congr 1; ext t; ring
    _ = _ := hw
    _ = _ := by congr 1; ext t; ring

/-- Mollification preserves square integrability. -/
theorem memLp_mol (ε : ℝ) (hε : 0 < ε) {f : E → ℝ} (hf : MemLp f 2 volume) :
    MemLp (mol ε hε f) 2 volume := by
  have h := TauCeti.normedBumpLp_ae_eq_convolution (by norm_num : (2 : ENNReal) ≠ ⊤)
    (molBump ε hε) hf
  exact (Lp.memLp _).ae_eq h

/-- Mollification is contractive in the squared L² norm. -/
theorem integral_sq_mol_le (ε : ℝ) (hε : 0 < ε) {f : E → ℝ} (hf : MemLp f 2 volume) :
    ∫ x, (mol ε hε f x) ^ 2 ≤ ∫ x, f x ^ 2 := by
  have hm := memLp_mol ε hε hf
  have h := TauCeti.eLpNorm_normed_convolution_le (by norm_num : (2 : ENNReal) ≠ ⊤)
    (molBump ε hε) hf
  rw [← CutoffRigidity.norm_toLp_sq hm, ← CutoffRigidity.norm_toLp_sq hf,
    Lp.norm_toLp, Lp.norm_toLp]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hf.eLpNorm_ne_top h) 2

/-- The mollifiers of radius `1 / (n + 1)` converge in L². -/
theorem tendsto_integral_sq_mol_sub (f : E → ℝ) (hf : MemLp f 2 volume) :
    Tendsto (fun n : ℕ => ∫ x, (mol (1 / ((n : ℝ) + 1)) (by positivity) f x - f x) ^ 2) atTop
      (𝓝 0) := by
  let radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have positive (n : ℕ) : 0 < radius n := by dsimp [radius]; positivity
  let bumps (n : ℕ) : ContDiffBump (0 : E) := molBump (radius n) (positive n)
  have hbumps : Tendsto (fun n => (bumps n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h := TauCeti.tendsto_eLpNorm_normed_convolution_sub
    (by norm_num : (2 : ENNReal) ≠ ⊤) hbumps hf
  have hreal := ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h).pow 2
  simp only [Function.comp_apply, ENNReal.toReal_zero, zero_pow (by decide : 2 ≠ 0)] at hreal
  refine hreal.congr fun n => ?_
  have hmem := (memLp_mol (radius n) (positive n) hf).sub hf
  change (eLpNorm (mol (radius n) (positive n) f - f) 2 volume).toReal ^ 2 =
    ∫ x, (mol (radius n) (positive n) f - f) x ^ 2
  rw [← CutoffRigidity.norm_toLp_sq hmem, Lp.norm_toLp]

/-- `n`-th mollification. -/
noncomputable def molN (n : ℕ) (f : E → ℝ) : E → ℝ :=
  mol (1 / ((n : ℝ) + 1)) (by positivity) f

theorem tendsto_molN_sq {f : E → ℝ} (hf : MemLp f 2 volume) :
    Filter.Tendsto (fun n => ∫ x, (molN n f x - f x) ^ 2) Filter.atTop (nhds 0) :=
  tendsto_integral_sq_mol_sub f hf

theorem molN_contDiff (n : ℕ) {f : E → ℝ} (hf : MemLp f 2 volume) :
    ContDiff ℝ ∞ (molN n f) :=
  mol_contDiff _ _ (hf.locallyIntegrable (by norm_num))

theorem molN_memLp (n : ℕ) {f : E → ℝ} (hf : MemLp f 2 volume) : MemLp (molN n f) 2 volume :=
  memLp_mol _ _ hf

theorem molN_isTest (n : ℕ) {f : E → ℝ} (hf : MemLp f 2 volume) (hc : AESupp f) :
    IsTest Set.univ (molN n f) := by
  obtain ⟨R, hR⟩ := hc
  have h1 : HasCompactSupport (molN n f) := mol_hasCompactSupport _ _ R hR
  exact ⟨molN_contDiff n hf, h1, Set.subset_univ _⟩

end CutoffRigidity.Riemann.Diff
