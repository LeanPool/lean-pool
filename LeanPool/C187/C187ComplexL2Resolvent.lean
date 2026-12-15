/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187SectorTiling
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Complexification of the actual real (L^2) operators on labeled configurations. -/

@[expose] public section

open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate Topology

noncomputable section

namespace C187.PassB

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

local notation "R₂" => Lp ℝ 2 μ
local notation "C₂" => Lp ℂ 2 μ

/-- Take the almost-everywhere real part. -/
def l2Re : C₂ →L[ℝ] R₂ := Complex.reCLM.compLpL 2 μ

/-- Take the almost-everywhere imaginary part. -/
def l2Im : C₂ →L[ℝ] R₂ := Complex.imCLM.compLpL 2 μ

/-- Include the actual real (L^2) data as complex (L^2) data. -/
def l2OfReal : R₂ →L[ℝ] C₂ := Complex.ofRealCLM.compLpL 2 μ

private theorem ae_l2Re (u : C₂) : l2Re u =ᵐ[μ] fun x ↦ (u x).re := by
  simpa only [l2Re, Complex.reCLM_apply] using Complex.reCLM.coeFn_compLpL u

private theorem ae_l2Im (u : C₂) : l2Im u =ᵐ[μ] fun x ↦ (u x).im := by
  simpa only [l2Im, Complex.imCLM_apply] using Complex.imCLM.coeFn_compLpL u

private theorem ae_l2OfReal (u : R₂) : l2OfReal u =ᵐ[μ] fun x ↦ (u x : ℂ) := by
  simpa only [l2OfReal, Complex.ofRealCLM_apply] using Complex.ofRealCLM.coeFn_compLpL u

@[simp] theorem l2Re_ofReal (u : R₂) : l2Re (l2OfReal u) = u := by
  apply Lp.ext
  filter_upwards [ae_l2Re (l2OfReal u), ae_l2OfReal u] with x hr ho
  rw [hr, ho, Complex.ofReal_re]

@[simp] theorem l2Im_ofReal (u : R₂) : l2Im (l2OfReal u) = 0 := by
  apply Lp.ext
  filter_upwards [ae_l2Im (l2OfReal u), ae_l2OfReal u, Lp.coeFn_zero (E := ℝ) (p := 2)
    (μ := μ)] with x hi ho hz
  rw [hi, ho, Complex.ofReal_im]
  exact hz.symm

theorem l2_eq_of_parts {u v : C₂} (hr : l2Re u = l2Re v) (hi : l2Im u = l2Im v) : u = v := by
  apply Lp.ext
  filter_upwards [ae_l2Re u, ae_l2Re v, ae_l2Im u, ae_l2Im v] with x hur hvr hui hvi
  exact Complex.ext (hur.symm.trans ((congrArg (fun w : R₂ ↦ w x) hr).trans hvr))
    (hui.symm.trans ((congrArg (fun w : R₂ ↦ w x) hi).trans hvi))

theorem l2Re_smul_complex (c : ℂ) (u : C₂) :
    l2Re (c • u) = c.re • l2Re u - c.im • l2Im u := by
  apply Lp.ext
  filter_upwards [ae_l2Re (c • u), Lp.coeFn_smul c u, ae_l2Re u, ae_l2Im u,
    Lp.coeFn_sub (c.re • l2Re u) (c.im • l2Im u),
    Lp.coeFn_smul c.re (l2Re u), Lp.coeFn_smul c.im (l2Im u)]
    with x h0 h1 h2 h3 h4 h5 h6
  simp only [h0, h1, h2, h3, h4, h5, h6, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Complex.mul_re]

theorem l2Im_smul_complex (c : ℂ) (u : C₂) :
    l2Im (c • u) = c.re • l2Im u + c.im • l2Re u := by
  apply Lp.ext
  filter_upwards [ae_l2Im (c • u), Lp.coeFn_smul c u, ae_l2Re u, ae_l2Im u,
    Lp.coeFn_add (c.re • l2Im u) (c.im • l2Re u),
    Lp.coeFn_smul c.re (l2Im u), Lp.coeFn_smul c.im (l2Re u)]
    with x h0 h1 h2 h3 h4 h5 h6
  simp only [h0, h1, h2, h3, h4, h5, h6, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Complex.mul_im]

/-- The complex L² state with the given real and imaginary parts. -/
def l2FromParts (u v : R₂) : C₂ := l2OfReal u + Complex.I • l2OfReal v

@[simp] private theorem l2Re_fromParts (u v : R₂) : l2Re (l2FromParts u v) = u := by
  simp [l2FromParts, l2Re_smul_complex]

@[simp] private theorem l2Im_fromParts (u v : R₂) : l2Im (l2FromParts u v) = v := by
  simp [l2FromParts, l2Im_smul_complex]

/-- Unique complex-linear extension of a bounded real operator, on the same measure. -/
def l2Complexify (R : R₂ →L[ℝ] R₂) : C₂ →L[ℂ] C₂ where
  toFun u := l2FromParts (R (l2Re u)) (R (l2Im u))
  map_add' u v := by
    apply l2_eq_of_parts <;> simp
  map_smul' c u := by
    change l2FromParts (R (l2Re (c • u))) (R (l2Im (c • u))) =
      c • l2FromParts (R (l2Re u)) (R (l2Im u))
    apply l2_eq_of_parts
    · simp only [l2Re_fromParts, l2Im_fromParts, l2Re_smul_complex, map_sub, map_smul]
    · simp only [l2Re_fromParts, l2Im_fromParts, l2Im_smul_complex, map_add, map_smul]
  cont := by
    have hr : Continuous (fun u : C₂ => l2OfReal (R (l2Re u))) :=
      l2OfReal.continuous.comp (R.continuous.comp l2Re.continuous)
    have hi : Continuous (fun u : C₂ => l2OfReal (R (l2Im u))) :=
      l2OfReal.continuous.comp (R.continuous.comp l2Im.continuous)
    exact hr.add ((continuous_const (y := Complex.I)).smul hi)

@[simp] theorem l2Re_complexify (R : R₂ →L[ℝ] R₂) (u : C₂) :
    l2Re (l2Complexify R u) = R (l2Re u) := l2Re_fromParts _ _

@[simp] theorem l2Im_complexify (R : R₂ →L[ℝ] R₂) (u : C₂) :
    l2Im (l2Complexify R u) = R (l2Im u) := l2Im_fromParts _ _

@[simp] theorem l2Complexify_ofReal (R : R₂ →L[ℝ] R₂) (u : R₂) :
    l2Complexify R (l2OfReal u) = l2OfReal (R u) := by
  apply l2_eq_of_parts <;> simp

@[simp] theorem l2Complexify_one : l2Complexify (1 : R₂ →L[ℝ] R₂) = 1 := by
  apply ContinuousLinearMap.ext
  intro u
  apply l2_eq_of_parts <;> simp

theorem l2Complexify_add (R S : R₂ →L[ℝ] R₂) :
    l2Complexify (R + S) = l2Complexify R + l2Complexify S := by
  apply ContinuousLinearMap.ext
  intro u
  apply l2_eq_of_parts <;> simp

theorem l2Complexify_mul (R S : R₂ →L[ℝ] R₂) :
    l2Complexify (R * S) = l2Complexify R * l2Complexify S := by
  apply ContinuousLinearMap.ext
  intro u
  change l2Complexify (R.comp S) u = l2Complexify R (l2Complexify S u)
  apply l2_eq_of_parts <;> simp

theorem l2Complexify_real_smul (r : ℝ) (R : R₂ →L[ℝ] R₂) :
    l2Complexify (r • R) = r • l2Complexify R := by
  apply ContinuousLinearMap.ext
  intro u
  apply l2_eq_of_parts <;> simp

/-- The physical complex configuration space uses the same Lebesgue measure as the real space. -/
abbrev ComplexConfigurationL2 (N M : ℕ) := Lp ℂ 2 (volume : Measure (Configuration N M))

/-- Complexify the actual physical operator on labeled configurations. -/
abbrev complexifyConfigurationL2 {N M : ℕ}
    (R : ConfigurationL2 N M →L[ℝ] ConfigurationL2 N M) :
    ComplexConfigurationL2 N M →L[ℂ] ComplexConfigurationL2 N M := l2Complexify R

theorem re_inner_l2_eq_parts (u v : C₂) :
    (⟪u, v⟫_ℂ).re = ⟪l2Re u, l2Re v⟫_ℝ + ⟪l2Im u, l2Im v⟫_ℝ := by
  change RCLike.re ⟪u, v⟫_ℂ = _
  rw [L2.inner_def (𝕜 := ℂ) u v, ← integral_re (L2.integrable_inner (𝕜 := ℂ) u v)]
  rw [L2.inner_def (𝕜 := ℝ) (l2Re u) (l2Re v),
    L2.inner_def (𝕜 := ℝ) (l2Im u) (l2Im v),
    ← integral_add (L2.integrable_inner (𝕜 := ℝ) (l2Re u) (l2Re v))
      (L2.integrable_inner (𝕜 := ℝ) (l2Im u) (l2Im v))]
  apply integral_congr_ae
  filter_upwards [ae_l2Re u, ae_l2Re v, ae_l2Im u, ae_l2Im v] with x hur hvr hui hvi
  simp only [hur, hvr, hui, hvi, Real.inner_apply,
    RCLike.inner_apply' (𝕜 := ℂ)]
  change (conj (u x) * v x).re =
    (u x).re * (v x).re + (u x).im * (v x).im
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]

/-- Real pairings can be read back from the complex operator on actual included data. -/
theorem complexified_real_pairing (R : R₂ →L[ℝ] R₂) (u v : R₂) :
    (⟪l2Complexify R (l2OfReal u), l2OfReal v⟫_ℂ).re = ⟪R u, v⟫_ℝ := by
  simp [re_inner_l2_eq_parts]

theorem l2Complexify_isSymmetric {R : R₂ →L[ℝ] R₂} (hR : R.IsSymmetric) :
    (l2Complexify R).IsSymmetric := by
  let T := l2Complexify R
  have hsym (x y : R₂) : ⟪R x, y⟫_ℝ = ⟪x, R y⟫_ℝ := hR x y
  have hreal (u v : C₂) : (⟪T u, v⟫_ℂ).re = (⟪u, T v⟫_ℂ).re := by
    simp only [T, re_inner_l2_eq_parts, l2Re_complexify, l2Im_complexify, hsym]
  intro u v
  change ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ
  apply Complex.ext (hreal u v)
  have him := hreal u (Complex.I • v)
  simpa only [map_smul, inner_smul_right, Complex.I_mul_re, neg_inj] using him

theorem l2Complexify_isSelfAdjoint {R : R₂ →L[ℝ] R₂} (hR : IsSelfAdjoint R) :
    IsSelfAdjoint (l2Complexify R) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (l2Complexify_isSymmetric (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hR))

theorem l2Complexify_isPositive {R : R₂ →L[ℝ] R₂} (hR : R.IsPositive) :
    (l2Complexify R).IsPositive := by
  refine ⟨l2Complexify_isSymmetric hR.isSymmetric, fun u ↦ ?_⟩
  change 0 ≤ (⟪l2Complexify R u, u⟫_ℂ).re
  rw [re_inner_l2_eq_parts, l2Re_complexify, l2Im_complexify]
  exact add_nonneg (hR.inner_nonneg_left (l2Re u)) (hR.inner_nonneg_left (l2Im u))

private theorem norm_sq_l2_eq_parts (u : C₂) :
    ‖u‖ ^ 2 = ‖l2Re u‖ ^ 2 + ‖l2Im u‖ ^ 2 := by
  calc
    _ = (⟪u, u⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) u
    _ = _ := by simp only [re_inner_l2_eq_parts, real_inner_self_eq_norm_sq]

theorem norm_l2Complexify_le (R : R₂ →L[ℝ] R₂) : ‖l2Complexify R‖ ≤ ‖R‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R)
  intro u
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hre := pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm (l2Re u)) 2
  have him := pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm (l2Im u)) 2
  calc
    _ = ‖R (l2Re u)‖ ^ 2 + ‖R (l2Im u)‖ ^ 2 := by
      rw [norm_sq_l2_eq_parts, l2Re_complexify, l2Im_complexify]
    _ ≤ (‖R‖ * ‖l2Re u‖) ^ 2 + (‖R‖ * ‖l2Im u‖) ^ 2 := add_le_add hre him
    _ = (‖R‖ * ‖u‖) ^ 2 := by
      simp only [mul_pow, norm_sq_l2_eq_parts u]
      ring

/-- Pointwise norm convergence of real operators carries to their complexifications. -/
theorem tendsto_l2Complexify_apply {ι : Type*} {F : Filter ι}
    {A : ι → R₂ →L[ℝ] R₂} {R : R₂ →L[ℝ] R₂}
    (h : ∀ f : R₂, Tendsto (fun n ↦ A n f) F (𝓝 (R f))) (u : C₂) :
    Tendsto (fun n ↦ l2Complexify (A n) u) F (𝓝 (l2Complexify R u)) := by
  change Tendsto
    (fun n ↦ l2OfReal (A n (l2Re u)) + Complex.I • l2OfReal (A n (l2Im u))) F
    (𝓝 (l2OfReal (R (l2Re u)) + Complex.I • l2OfReal (R (l2Im u))))
  have hr := (l2OfReal.continuous.tendsto (R (l2Re u))).comp (h (l2Re u))
  have hi := (l2OfReal.continuous.tendsto (R (l2Im u))).comp (h (l2Im u))
  exact hr.add (tendsto_const_nhds.smul hi)

end C187.PassB

end
