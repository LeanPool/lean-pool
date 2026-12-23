/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.Mollification
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Coordinate mollifiers of radius `1 / (k + 1)`
-/

public section

namespace PLaplace

section

open MeasureTheory Filter Topology
open scoped ContDiff
open Set Metric ContinuousLinearMap
open scoped ENNReal Convolution
variable {n : ℕ}

/-- The mollifier bump of outer radius `1 / (k + 1)`. -/
@[expose] noncomputable def mollifierBumpAtLevel (n k : ℕ) : ContDiffBump (0 : Fin n → ℝ) where
  rIn := 1 / (2 * ((k : ℝ) + 1))
  rOut := 1 / ((k : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- The normalized mollifier `ρ_k`, supported in the ball of radius `1 / (k + 1)`. -/
@[expose] noncomputable def mollifierAtLevel (n k : ℕ) : (Fin n → ℝ) → ℝ :=
    (mollifierBumpAtLevel n k).normed volume

/-- The mollification `ρ_k ⋆ v`. -/
@[expose] noncomputable def mollifyAtLevel (k : ℕ) (v : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  mollifierAtLevel n k ⋆[lsmul ℝ ℝ, volume] v

/-- Young's inequality for the normalized mollifier: `‖ρ_k ⋆ v‖_r ≤ ‖v‖_r`. -/
theorem eLpNorm_mollifyAtLevel_le {r : ℝ} (hr : 1 ≤ r) (k : ℕ) {v : (Fin n → ℝ) → ℝ}
    (hv : StronglyMeasurable v) (_hvl : LocallyIntegrable v volume) :
    eLpNorm (mollifyAtLevel k v) (ENNReal.ofReal r) volume ≤ eLpNorm v (ENNReal.ofReal r) volume :=
  eLpNorm_mollify_le (ENNReal.one_le_ofReal.2 hr) ENNReal.ofReal_ne_top
    (mollifierBumpAtLevel n k) hv.aestronglyMeasurable

/-- Mollification converges in `Lʳ(ℝⁿ)`. -/
theorem eventually_eLpNorm_mollifyAtLevel_sub_le {r : ℝ} (hr : 1 ≤ r) {v : (Fin n → ℝ) → ℝ}
    (_hv : StronglyMeasurable v) (hvp : MemLp v (ENNReal.ofReal r) volume) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, eLpNorm (mollifyAtLevel k v - v) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal η
        := by
  have hRadius : Tendsto (fun k => (mollifierBumpAtLevel n k).rOut) atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact ((ENNReal.tendsto_nhds_zero.1
    (tendsto_mollify (ENNReal.one_le_ofReal.2 hr) ENNReal.ofReal_ne_top hRadius hvp))
    _ (ENNReal.ofReal_pos.2 hη))

/-- The normalized mollifier at each level is smooth. -/
theorem contDiff_mollifierAtLevel (k : ℕ) : ContDiff ℝ ∞ (mollifierAtLevel n k) :=
  (mollifierBumpAtLevel n k).contDiff_normed

/-- The normalized mollifier at each level has compact support. -/
theorem hasCompactSupport_mollifierAtLevel (k : ℕ) : HasCompactSupport (mollifierAtLevel n k) :=
  (mollifierBumpAtLevel n k).hasCompactSupport_normed

/-- Mollification of a locally integrable function is smooth. -/
theorem contDiff_mollifyAtLevel (k : ℕ) {v : (Fin n → ℝ) → ℝ} (hv : LocallyIntegrable v volume) :
    ContDiff ℝ ∞ (mollifyAtLevel k v) :=
  (hasCompactSupport_mollifierAtLevel k).contDiff_convolution_left (lsmul ℝ ℝ)
      (contDiff_mollifierAtLevel k) hv

/-- Mollification commutes with subtraction of locally integrable functions. -/
theorem mollifyAtLevel_sub (k : ℕ) {v g : (Fin n → ℝ) → ℝ} (hv : LocallyIntegrable v volume)
    (hg : LocallyIntegrable g volume) : mollifyAtLevel k (v - g) = mollifyAtLevel k v -
        mollifyAtLevel k g := by
  have e : ∀ {h : (Fin n → ℝ) → ℝ}, LocallyIntegrable h volume →
      ConvolutionExists (mollifierAtLevel n k) h (lsmul ℝ ℝ) volume := fun hh =>
    (hasCompactSupport_mollifierAtLevel k).convolutionExists_left (lsmul ℝ ℝ)
      (contDiff_mollifierAtLevel k).continuous hh
  have h := (e (hv.sub hg)).distrib_add (e hg)
  rw [sub_add_cancel] at h
  unfold mollifyAtLevel
  rw [h, add_sub_cancel_right]

/-- The derivative of a mollification is the mollification of the weak derivative. -/
theorem fderiv_mollifyAtLevel (k : ℕ) {v H : (Fin n → ℝ) → ℝ} (hv : LocallyIntegrable v volume)
    (i : Fin n)
    (hw : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, v x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, H x * φ x) (x : Fin n → ℝ) :
    fderiv ℝ (mollifyAtLevel k v) x (Pi.single i 1) = mollifyAtLevel k H x := by
  set ρ := mollifierAtLevel n k with hρ
  set e : Fin n → ℝ := Pi.single i 1 with he
  have hρc : HasCompactSupport ρ := hasCompactSupport_mollifierAtLevel k
  have hρs : ContDiff ℝ ∞ ρ := contDiff_mollifierAtLevel k
  have hd := hρc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) (hρs.of_le (by simp)) hv x
  have hint : Integrable (fun t => ((lsmul ℝ ℝ).precompL (Fin n → ℝ)) (fderiv ℝ ρ t)
      (v (x - t))) volume :=
    (hρc.fderiv (𝕜 := ℝ)).convolutionExists_left _ (hρs.continuous_fderiv (by simp)) hv x
  have h1 : fderiv ℝ (mollifyAtLevel k v) x e = ∫ t, fderiv ℝ ρ (x - t) e * v t := by
    change fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, volume] v) x e = _
    rw [hd.fderiv, convolution_def, ContinuousLinearMap.integral_apply hint]
    simp only [precompL_apply, lsmul_apply, smul_eq_mul]
    refine (integral_sub_left_eq_self _ volume x).symm.trans ?_
    simp only [sub_sub_cancel]
  have hφs : ContDiff ℝ ∞ (fun t => ρ (x - t)) := hρs.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport (fun t => ρ (x - t)) :=
    hρc.comp_homeomorph (Homeomorph.subLeft x)
  have hφd : ∀ t, fderiv ℝ (fun t => ρ (x - t)) t e = -(fderiv ℝ ρ (x - t) e) := by
    intro t
    have h2 : HasFDerivAt (fun t => ρ (x - t))
        ((fderiv ℝ ρ (x - t)).comp (-ContinuousLinearMap.id ℝ (Fin n → ℝ))) t :=
      ((hρs.differentiable (by simp)) (x - t)).hasFDerivAt.comp t
        ((hasFDerivAt_id t).const_sub x)
    rw [h2.fderiv]
    simp
  have hw' := hw _ hφs hφc
  simp only [hφd, mul_neg, integral_neg, neg_inj] at hw'
  rw [h1]
  change _ = (ρ ⋆[lsmul ℝ ℝ, volume] H) x
  rw [convolution_lsmul_swap]
  calc ∫ t, fderiv ℝ ρ (x - t) e * v t = ∫ t, v t * fderiv ℝ ρ (x - t) e := by
        congr 1; ext t; ring
    _ = ∫ t, H t * ρ (x - t) := hw'
    _ = ∫ t, ρ (x - t) • H t := by
        congr 1; ext t; rw [smul_eq_mul]; ring

/-- The normalized mollifier at each level is integrable. -/
theorem integrable_mollifierAtLevel (k : ℕ) : Integrable (mollifierAtLevel n k) :=
  (mollifierBumpAtLevel n k).integrable_normed

/-- The normalized mollifier has integral one. -/
theorem integral_mollifierAtLevel (k : ℕ) : ∫ x, mollifierAtLevel n k x = 1 :=
  (mollifierBumpAtLevel n k).integral_normed

/-- The normalized mollifier is nonnegative. -/
theorem mollifierAtLevel_nonneg (k : ℕ) (x : Fin n → ℝ) : 0 ≤ mollifierAtLevel n k x :=
  (mollifierBumpAtLevel n k).nonneg_normed x

/-- The nonnegative integral of the normalized mollifier is one. -/
theorem lintegral_mollifierAtLevel (k : ℕ) : ∫⁻ x, ENNReal.ofReal (mollifierAtLevel n k x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_mollifierAtLevel k)
    (Eventually.of_forall (mollifierAtLevel_nonneg k)), integral_mollifierAtLevel,
        ENNReal.ofReal_one]

/-- The support of the mollifier at level `k` is the ball of radius `1 / (k + 1)`. -/
theorem support_mollifierAtLevel (k : ℕ) :
    Function.support (mollifierAtLevel n k) = ball 0 (1 / ((k : ℝ) + 1)) :=
  (mollifierBumpAtLevel n k).support_normed_eq

end

end PLaplace

end
