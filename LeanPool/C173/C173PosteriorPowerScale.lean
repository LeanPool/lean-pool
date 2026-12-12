/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # A single positive fibre moment controls a finite family of grades -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace C173.Call47
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Moment monotonicity on a probability space, the Jensen form of
the generalized Hölder step. The common scale is the positive (k)th
root of the (k)th moment. -/
theorem integrals_power_le_common_scale [IsProbabilityMeasure μ] {W : X → ℝ}
    (hWm : Measurable W) (hW : ∀ x, 1 ≤ W x) {k : ℕ} (hk : 0 < k)
    (hI : Integrable (fun x ↦ (W x) ^ k) μ) :
    let A := ∫ x, (W x)^k ∂μ
    let M := A^((k:ℝ)⁻¹)
    1 ≤ M ∧ M^k = A ∧
      ∀ j ≤ k, Integrable (fun x ↦ (W x)^j) μ ∧
        (∫ x, (W x)^j ∂μ) ≤ M^j := by
  let A := ∫ x, (W x)^k ∂μ
  let M := A^((k:ℝ)⁻¹)
  have hw (x : X) : 0 ≤ W x := le_trans zero_le_one (hW x)
  have hA : 1 ≤ A := by
    have h := integral_mono (integrable_const (1:ℝ)) hI (fun x ↦ one_le_pow₀ (hW x))
    simpa [A,measureReal_def] using h
  have hA₀ : 0 ≤ A := le_trans zero_le_one hA
  have hM : 1 ≤ M := Real.one_le_rpow hA (by positivity)
  have hM₀ : 0 ≤ M := le_trans zero_le_one hM
  have hMp : M^k = A := Real.rpow_inv_natCast_pow hA₀ hk.ne'
  refine ⟨hM,hMp,fun j hj ↦ ?_⟩
  have hIj : Integrable (fun x ↦ (W x)^j) μ :=
    hI.mono' (hWm.pow_const j).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (hw x) _)]
      exact pow_le_pow_right₀ (hW x) hj)
  refine ⟨hIj, ?_⟩
  by_cases hj0 : j = 0
  · subst j
    simp
  let p := (k:ℝ)/(j:ℝ)
  have hjR : 0 < (j:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hj0)
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hp : 1 ≤ p := (one_le_div hjR).2 (by exact_mod_cast hj)
  have hpr : 0 < p := zero_lt_one.trans_le hp
  have hjp : (j:ℝ)*p = k := by
    dsimp only [p]
    field_simp [hjR.ne']
  have hEq (x : X) : ((W x)^j)^p = (W x)^k := by
    rw [← Real.rpow_natCast_mul (hw x),hjp,Real.rpow_natCast]
  have hIjp : Integrable (fun x ↦ ((W x)^j)^p) μ := by
    simpa only [hEq] using hI
  have hJ := (convexOn_rpow hp).map_integral_le
    (Real.continuous_rpow_const hpr.le).continuousOn isClosed_Ici
    (Eventually.of_forall (fun x ↦ pow_nonneg (hw x) j)) hIj hIjp
  have hL : 0 ≤ ∫ x, (W x)^j ∂μ := integral_nonneg (fun x ↦ pow_nonneg (hw x) j)
  apply (Real.rpow_le_rpow_iff hL (pow_nonneg hM₀ _) hpr).mp
  rw [← Real.rpow_natCast_mul hM₀,hjp,Real.rpow_natCast,hMp]
  simpa only [hEq,A] using hJ

/-- The same original (R/r_0)-weighted fibre controls all normalized
conditional jet ratios of order (jle k) by (C_j M^j). Crucially,
(r_0M^k) is the original unnormalized weighted moment, so the common
moment bound needs no inverse observed density. -/
theorem posterior_weighted_moment_scale (R W : X → ℝ) (P : ℕ → X → ℝ) (C : ℕ → ℝ)
    (hRm : Measurable R) (hWm : Measurable W) (hW : ∀ x, 1 ≤ W x)
    (hR₀ : ∀ x, 0 ≤ R x) (hR : Integrable R μ) (hr : 0 < ∫ x, R x ∂μ)
    {k : ℕ} (hk : 0 < k) (hkI : Integrable (fun x ↦ R x * (W x) ^ k) μ)
    (hC : ∀ j, 0 ≤ C j) (hP : ∀ j ≤ k, Measurable (P j))
    (hGrowth : ∀ j ≤ k, ∀ x, |P j x| ≤ C j * (W x) ^ j) :
    let r := ∫ x, R x ∂μ
    ∃ M ≥ 1, r*M^k = (∫ x, R x*(W x)^k ∂μ) ∧
      ∀ j ≤ k, |(∫ x, R x*P j x ∂μ)/r| ≤ C j*M^j := by
  let r := ∫ x, R x ∂μ
  let w (x : X) := ENNReal.ofReal (R x/r)
  let νp := μ.withDensity w
  have hm : Measurable w := ENNReal.measurable_ofReal.comp (hRm.div_const r)
  have hfin : ∀ᵐ x ∂μ, w x < ∞ := Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)
  have hwr (x : X) : (w x).toReal = R x/r := ENNReal.toReal_ofReal (div_nonneg (hR₀ x) hr.le)
  let : IsProbabilityMeasure νp := ⟨by
    change μ.withDensity w univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ x, ENNReal.ofReal (R x/r) ∂μ) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal (hR.div_const r)
      (Eventually.of_forall (fun x ↦ div_nonneg (hR₀ x) hr.le))]
    rw [integral_div]
    change ENNReal.ofReal (r/r) = 1
    rw [div_self hr.ne', ENNReal.ofReal_one]⟩
  have hIp (f : X → ℝ) (h : Integrable (fun x ↦ R x*f x) μ) : Integrable f νp := by
    apply (integrable_withDensity_iff_integrable_smul' hm hfin).mpr
    simpa only [hwr, smul_eq_mul, div_mul_eq_mul_div] using h.div_const r
  have hμp (f : X → ℝ) : (∫ x, f x ∂νp) = (∫ x, R x*f x ∂μ)/r := by
    rw [integral_withDensity_eq_integral_toReal_smul hm hfin]
    simp only [hwr, smul_eq_mul, div_mul_eq_mul_div, integral_div]
  let M := (∫ x, (W x)^k ∂νp)^((k:ℝ)⁻¹)
  obtain ⟨hM,hMk,hJ⟩ := integrals_power_le_common_scale hWm hW hk (hIp _ hkI)
  refine ⟨M,hM,?_,fun j hj ↦ ?_⟩
  · change r*M^k = _
    rw [show M^k = ∫ x, (W x)^k ∂νp from hMk,hμp,mul_div_cancel₀ _ hr.ne']
  · rw [← hμp]
    obtain ⟨hi,hb⟩ := hJ j hj
    have hAB : Integrable (fun x ↦ C j*(W x)^j) νp := hi.const_mul (C j)
    have hpI : Integrable (P j) νp :=
      hAB.mono' (hP j hj).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs] using hGrowth j hj x)
    have hh : (∫ x, |P j x| ∂νp) ≤ ∫ x, C j*(W x)^j ∂νp :=
      integral_mono hpI.abs hAB (hGrowth j hj)
    exact abs_integral_le_integral_abs.trans (hh.trans (by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hb (hC j)))

end C173.Call47
