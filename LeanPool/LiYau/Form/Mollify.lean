/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import LeanPool.LiYau.Form.Weak

/-!
# Time regularization in the form norm

Testing with ζ(s) = η(t−s) gives the slice equation at each interior time.
All derivatives of the smoothing kernel give further solutions.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff

namespace LiYau.FormData

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℝ → F} {η : ℝ → ℝ}

/-- Time convolution of an `F`-valued function with a scalar kernel. -/
noncomputable def smoothTime (f : ℝ → F) (η : ℝ → ℝ) : ℝ → F :=
  convolution f η (ContinuousLinearMap.lsmul ℝ ℝ).flip volume

lemma smoothTime_eq (t : ℝ) : smoothTime f η t = ∫ s, η (t-s) • f s := rfl

lemma smoothTime_smooth (hf : MemLp f 2 volume) (hk : HasCompactSupport η)
    (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (smoothTime f η) :=
  hk.contDiff_convolution_right _ (hf.locallyIntegrable (by norm_num)) hη

lemma smoothTime_deriv (hf : MemLp f 2 volume) (hk : HasCompactSupport η)
    (hη : ContDiff ℝ ∞ η) (t : ℝ) :
    HasDerivAt (smoothTime f η) (smoothTime f (deriv η) t) t :=
  hk.hasDerivAt_convolution_right _ (hf.locallyIntegrable (by norm_num))
    (hη.of_le (by simp)) t

variable [CompleteSpace F]

lemma smoothTime_pair (hf : MemLp f 2 volume) (hk : HasCompactSupport η)
    (hη : Continuous η) (L : F →L[ℝ] ℝ) (t : ℝ) :
    L (smoothTime f η t) = ∫ s, η (t-s) * L (f s) := by
  have hc : HasCompactSupport (fun s => η (t-s)) := by
    simp only [sub_eq_add_neg]
    exact hk.comp_homeomorph ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft t))
  have hi := (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    (hη.comp (show Continuous (fun s => t-s) by fun_prop)) hc
  simp only [Function.comp_apply] at hi
  rw [smoothTime_eq,← L.integral_comp_comm hi]
  simp [smul_eq_mul]

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}
  {D : FormData μ F} {J : Set ℝ} {O : Set X}

/-- Pointwise in time, against every compactly supported spatial test. -/
lemma Equation.slice (he : D.Equation J O f) (hf : MemLp f 2 volume)
    (hk : HasCompactSupport η) (hη : ContDiff ℝ ∞ η)
    {t : ℝ} (ht : ∀ s, t - s ∈ tsupport η → s ∈ interior J)
    {φ : F} (hφ : D.Test O φ) :
    D.mass φ (deriv (smoothTime f η) t) + D.energy (smoothTime f η t) φ = 0 := by
  have hh := he (fun s => η (t-s)) (hη.comp (by fun_prop))
    (fun s hs => ht s (tsupport_comp_subset_preimage η
      (show Continuous (fun s => t-s) by fun_prop) hs)) φ hφ
  have hd (s : ℝ) : deriv (fun s => η (t-s)) s = -deriv η (t-s) := by
    have hs : HasDerivAt (fun x : ℝ => t-x) (-1) s := (hasDerivAt_id' s).const_sub t
    simpa only [Function.comp_def,mul_neg_one] using
      (((hη.differentiable (by simp)) (t-s)).hasDerivAt.comp s hs).deriv
  simp_rw [hd,neg_mul] at hh
  rw [integral_neg] at hh
  rw [(smoothTime_deriv hf hk hη t).deriv,
      smoothTime_pair hf hk.deriv (hη.continuous_deriv (by simp))]
  change _ + D.energy.flip φ (smoothTime f η t) = _
  rw [smoothTime_pair hf hk hη.continuous]
  simp only [ContinuousLinearMap.flip_apply]
  rw [← hh]
  exact add_neg_cancel _

omit [CompleteSpace F] in
/-- Integration by parts recovers the weak formulation from the slice equation. -/
lemma equation_of_slice (hc : ContDiff ℝ ∞ f) (hJ : IsCompact J)
    (hs : ∀ t ∈ interior J, ∀ φ, D.Test O φ →
      D.mass φ (deriv f t) + D.energy (f t) φ = 0) : D.Equation J O f := by
  intro ζ hζ hz φ hφ
  have hk : HasCompactSupport ζ := hJ.of_isClosed_subset (isClosed_tsupport _)
    (hz.trans interior_subset)
  let v := fun s => D.mass φ (f s)
  let w := fun s => D.mass φ (deriv f s)
  have hv : Continuous v := (D.mass φ).continuous.comp hc.continuous
  have hw : Continuous w := (D.mass φ).continuous.comp (hc.continuous_deriv (by simp))
  have hd : ∀ x ∈ tsupport ζ, HasDerivAt v (w x) x := fun x _ =>
    (D.mass φ).hasFDerivAt.comp_hasDerivAt x ((hc.differentiable (by simp)) x).hasDerivAt
  have hh := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := ζ) (u' := deriv ζ) (fun x _ => ((hζ.differentiable (by simp)) x).hasDerivAt) hd
    (hζ.continuous.mul hw |>.integrable_of_hasCompactSupport hk.mul_right)
    ((hζ.continuous_deriv (by simp)).mul hv |>.integrable_of_hasCompactSupport hk.deriv.mul_right)
    (hζ.continuous.mul hv |>.integrable_of_hasCompactSupport hk.mul_right)
  have h : (∫ s, deriv ζ s * v s) = -(∫ s, ζ s * w s) := by linarith
  refine h.trans ?_
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  by_cases hn : ζ s = 0
  · simp [hn]
  have he := hs s (hz (subset_closure hn)) φ hφ
  dsimp only [w]
  rw [← mul_neg,neg_eq_of_add_eq_zero_right he]

/-- Every time derivative of the regularization solves the integrated heat
equation on each smaller window separated from the ends by the kernel radius. -/
theorem Equation.regularize (he : D.Equation J O f) (hf : MemLp f 2 volume)
    (hk : HasCompactSupport η) (hη : ContDiff ℝ ∞ η)
    {K : Set ℝ} (hc : IsCompact K)
    (ht : ∀ t ∈ interior K, ∀ s, t - s ∈ tsupport η → s ∈ interior J) (n : ℕ) :
    D.Equation K O (iteratedDeriv n (smoothTime f η)) := by
  induction n generalizing η with
  | zero =>
    rw [iteratedDeriv_zero]
    exact equation_of_slice (smoothTime_smooth hf hk hη) hc
      (fun t h φ hφ => he.slice hf hk hη (ht t h) hφ)
  | succ n ih =>
    have hd : deriv (smoothTime f η) = smoothTime f (deriv η) :=
      funext fun t => (smoothTime_deriv hf hk hη t).deriv
    rw [iteratedDeriv_succ',hd]
    exact ih hk.deriv (contDiff_infty_iff_deriv.mp hη).2
      (fun t h s hs => ht t h s (tsupport_deriv_subset hs))

end LiYau.FormData
