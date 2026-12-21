/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Saddles.BarredReference
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Saddles.LatticeEdge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform shifted estimates for the free and barred scaled discrete Airy entries. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem saddle_entry_bound {δ entry C E : ℝ} {F : ℝ → ℂ} {G : ℝ → ℝ}
    (hd : 0 < δ)
    (he : (entry : ℂ) = -(δ : ℂ)⁻¹ * (∫ t in -Real.pi..Real.pi, F t) /
      (2 * Real.pi * Complex.I))
    (hG : IntervalIntegrable G volume (-Real.pi) Real.pi)
    (hdom : ∀ t, ‖F t‖ ≤ Real.exp E * G t)
    (hint : (∫ t in -Real.pi..Real.pi, G t) ≤ C * δ) :
    |entry| ≤ C / (2 * Real.pi) * Real.exp E := by
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le
    (f := F) (g := fun t => Real.exp E * G t) (neg_le_self Real.pi_pos.le)
    (Eventually.of_forall fun t _ => hdom t) (hG.const_mul (Real.exp E))
  rw [intervalIntegral.integral_const_mul] at hnorm
  have hprod := mul_le_mul_of_nonneg_left hint (Real.exp_nonneg E)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, he, norm_div, norm_mul, norm_neg, norm_inv,
    Complex.norm_of_nonneg hd.le, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_of_nonneg Real.pi_pos.le]
  calc
    _ ≤ δ⁻¹ * (Real.exp E * (C * δ)) / (2 * Real.pi) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hnorm.trans hprod) (inv_nonneg.mpr hd.le)) (by positivity)
    _ = _ := by field_simp

private theorem saddle_integrable_reference (bar : Bool) (ε r : TASEP.Positive)
    (n : ℕ+) (y p : ℤ) {z v : ℝ → ℂ} (hz : Continuous z) (hv : Continuous v)
    (havoid : ∀ t, 1 + z t ≠ 0 ∧ 1 - z t ≠ 0) :
    IntervalIntegrable (fun t => ‖deformWeight bar ε r n y p (z t) * v t‖)
      volume (-Real.pi) Real.pi := by
  have hw : Continuous (fun t => deformWeight bar ε r n y p (z t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨hp, hm⟩ := havoid t
    exact (deformWeight_differentiableAt bar ε r n y p
      (fun h => hp (by rw [h]; ring)) (fun h => hm (by rw [h]; ring))).continuousAt.comp
        hz.continuousAt
  exact (hw.mul hv).norm.intervalIntegrable _ _

private theorem saddle_log_one_sub {l : ℝ} (hl : 0 < l) (hsmall : l ≤ 1 / 2) :
    l ≤ -Real.log (1 - l) ∧ -Real.log (1 - l) ≤ 2 * l := by
  have hm : 0 < 1 - l := by linarith
  have h₁ := Real.log_le_sub_one_of_pos hm
  have h₂ := Real.one_sub_inv_le_log_of_pos hm
  have h₃ : (1 - l)⁻¹ ≤ 1 + 2 * l := by
    rw [inv_le_iff_one_le_mul₀ hm]
    nlinarith only [mul_nonneg hl.le (show 0 ≤ 1 - 2 * l by linarith)]
  constructor <;> linarith only [h₁, h₂, h₃]

private theorem saddle_free_multiplier (δ a : ℝ) (hd : 0 < δ) (ha : 0 < a)
    (hl' : a * δ ≤ 1 / 2) (k : ℤ) (j : ℕ) :
    (1 - a * δ) ^ ((j : ℤ) - k) ≤
      Real.exp (a * min (δ * (k : ℝ)) 0 + 2 * a * max (δ * (k : ℝ)) 0 - a * δ * j) := by
  let l := a * δ
  have hl : 0 < l := mul_pos ha hd
  have hm : 0 < 1 - l := by linarith
  have hj : 0 ≤ (j : ℝ) := by positivity
  obtain ⟨h₁, h₂⟩ := saddle_log_one_sub hl hl'
  apply (Real.log_le_iff_le_exp (zpow_pos hm _)).mp
  rw [Real.log_zpow, Int.cast_sub, Int.cast_natCast]
  change ((j : ℝ) - (k : ℝ)) * Real.log (1 - l) ≤ _
  have hJ := mul_le_mul_of_nonneg_left h₁ hj
  by_cases hk : k ≤ 0
  · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    have hK := mul_le_mul_of_nonpos_left h₁ hk'
    have hdk := mul_nonpos_of_nonneg_of_nonpos hd.le hk'
    rw [min_eq_left hdk, max_eq_right hdk]
    rw [show a * (δ * (k : ℝ)) + 2 * a * 0 - a * δ * j =
      l * (k : ℝ) - l * j by dsimp [l]; ring]
    nlinarith only [hK, hJ]
  · have hk' : 0 ≤ (k : ℝ) := by exact_mod_cast (le_of_not_ge hk)
    have hK := mul_le_mul_of_nonneg_left h₂ hk'
    have hdk := mul_nonneg hd.le hk'
    rw [min_eq_right hdk, max_eq_left hdk, mul_zero, zero_add]
    rw [show 2 * a * (δ * (k : ℝ)) - a * δ * j =
      2 * l * (k : ℝ) - l * j by dsimp [l]; ring]
    nlinarith only [hK, hJ]

private theorem saddle_bar_multiplier (ε : TASEP.Positive) (a : ℝ) (ha : 0 < a)
    (hl' : a * Real.sqrt ε.val ≤ 1 / 2) (θ : ℝ) (k : ℤ) (hk : k ≤ 0) (j d : ℕ) :
    let l := a * Real.sqrt ε.val
    let z := saddlesBarCurve l θ
    ‖(1 + z) ^ (k - (j : ℤ)) * (1 - z ^ 2) ^ d‖ ≤
      Real.exp (a * Real.sqrt ε.val * ((k : ℝ) - (j : ℝ)) / 2 - a ^ 2 * ε.val * (d : ℝ)) := by
  let δ := Real.sqrt ε.val
  let l := a * δ
  let z := saddlesBarCurve l θ
  let ρ := 1 - l ^ 2
  have hl : 0 < l := mul_pos ha (Real.sqrt_pos_of_pos ε.property)
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    nlinarith only [hl, hl', mul_nonneg hl.le (sub_nonneg.mpr hl')]
  have hplus := saddles_barCurve_plus_lower l θ hl hl'
  have hlp : 0 < 1 + l := by positivity
  have hzp : 0 < ‖1 + z‖ := hlp.trans_le hplus
  have hlog : l / 2 ≤ Real.log ‖1 + z‖ := by
    refine le_trans ?_ (Real.log_le_log hlp hplus)
    have h := Real.one_sub_inv_le_log_of_pos hlp
    have hb : (1 + l)⁻¹ ≤ 1 - l / 2 := by
      rw [inv_le_iff_one_le_mul₀ hlp]
      nlinarith only [mul_nonneg hl.le (show 0 ≤ 1 - l by linarith)]
    linarith only [h, hb]
  have hlogρ : Real.log ρ ≤ -l ^ 2 := by linarith only [Real.log_le_sub_one_of_pos hρ]
  have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
  have hq : (k : ℝ) - (j : ℝ) ≤ 0 := sub_nonpos_of_le (hk'.trans (by positivity))
  change ‖(1 + z) ^ (k - (j : ℤ)) * (1 - z ^ 2) ^ d‖ ≤ _
  rw [norm_mul, norm_zpow, norm_pow, saddles_barCurve_quad_norm l θ hl hl']
  apply (Real.log_le_iff_le_exp (mul_pos (zpow_pos hzp _) (pow_pos hρ _))).mp
  rw [Real.log_mul (zpow_pos hzp _).ne' (pow_pos hρ _).ne', Real.log_zpow, Real.log_pow,
    Int.cast_sub, Int.cast_natCast]
  have h₁ := mul_le_mul_of_nonpos_left hlog hq
  have h₂ := mul_le_mul_of_nonneg_left hlogρ (show 0 ≤ (d : ℝ) by positivity)
  have hs : l ^ 2 = a ^ 2 * ε.val := by rw [show l = a * δ by rfl, mul_pow, Real.sq_sqrt
    ε.property.le]
  change _ ≤ l * ((k : ℝ) - j) / 2 - a ^ 2 * ε.val * d
  rw [← hs]
  nlinarith only [h₁, h₂]

theorem scaledDiscreteAiry_free_shift_bound (r : TASEP.Positive) (R a : ℝ)
    (hR : 0 ≤ R) (ha : 0 < a) (hlarge : 6 * (R + 1) ≤ r.val * a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in positiveAtZero,
      ∀ (n : ℕ+) (y p : ℤ),
        |airySpatialCoord ε y p| ≤ R → |airyHeightCoord ε r n y p| ≤ R →
        ∀ (k : ℤ) (j : ℕ),
          let δ := Real.sqrt ε.val
          |scaledDiscreteAiry false ε r n (y - k) (p - (j : ℤ))| ≤
            C * Real.exp (a * min (δ * (k : ℝ)) 0 +
              2 * a * max (δ * (k : ℝ)) 0 - a * δ * (j : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := saddles_free_reference_integral r R a hR ha hlarge
  refine ⟨C / (2 * Real.pi), by positivity, ?_⟩
  filter_upwards [hbound, (deform_mesh_tendsto.const_mul a).eventually_le_const
      (by norm_num : a * 0 < (1 : ℝ) / 2)] with ε hε hl'
  intro n y p hX hH k j
  let δ := Real.sqrt ε.val
  let l := a * δ
  have hd : 0 < δ := Real.sqrt_pos_of_pos ε.property
  have hl : 0 < l := mul_pos ha hd
  have hl₁ : l < 1 := by linarith
  let z := saddlesFreeCircle l
  let v := saddlesFreeVelocity l
  have hz : Continuous z := by
    change Continuous (saddlesFreeCircle l)
    unfold saddlesFreeCircle
    fun_prop
  have hv : Continuous v := (hz.sub continuous_const).mul continuous_const
  have havoid (t : ℝ) : 1 + z t ≠ 0 ∧ 1 - z t ≠ 0 := saddles_freeCircle_avoids l t hl hl'
  refine saddle_entry_bound hd
    (saddles_scaled_entry_freeCircle ε r n (y - k) (p - (j : ℤ)) l hl hl₁)
    (saddle_integrable_reference false ε r n y p hz hv havoid) (fun t => ?_) (hε n y p hX hH)
  change ‖deformWeight false ε r n (y - k) (p - (j : ℤ)) (z t) * v t‖ ≤ _
  rw [saddles_deformWeight_free_shift ε r n y p k (j : ℤ) (havoid t).2,
    show deformWeight false ε r n y p (z t) * (1 - z t) ^ ((j : ℤ) - k) * v t =
      (1 - z t) ^ ((j : ℤ) - k) * (deformWeight false ε r n y p (z t) * v t) by ac_rfl,
    norm_mul, norm_zpow, saddles_freeCircle_minus_norm l t hl₁]
  exact mul_le_mul_of_nonneg_right (saddle_free_multiplier δ a hd ha hl' k j) (norm_nonneg _)

theorem scaledDiscreteAiry_bar_shift_bound (r : TASEP.Positive) (R a : ℝ)
    (hR : 0 ≤ R) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in positiveAtZero,
      ∀ (n : ℕ+) (y p : ℤ),
        |airySpatialCoord ε y p| ≤ R → |airyHeightCoord ε r n y p| ≤ R →
        ∀ (d : ℕ) (n' : ℕ+), n'.val + d = n.val →
          ∀ (k : ℤ), k ≤ 0 → ∀ j : ℕ,
            let δ := Real.sqrt ε.val
            |scaledDiscreteAiry true ε r n' (y - k - 2 * (d : ℤ)) (p - (j : ℤ))| ≤
              C * Real.exp (a * δ * ((k : ℝ) - (j : ℝ)) / 2 -
                a ^ 2 * ε.val * (d : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := saddles_bar_reference_integral r R a hR ha
  refine ⟨C / (2 * Real.pi), by positivity, ?_⟩
  filter_upwards [hbound, (deform_mesh_tendsto.const_mul a).eventually_le_const
      (by norm_num : a * 0 < (1 : ℝ) / 2)] with ε hε hl'
  intro n y p hX hH d n' hn k hk j
  let δ := Real.sqrt ε.val
  let l := a * δ
  have hd : 0 < δ := Real.sqrt_pos_of_pos ε.property
  have hl : 0 < l := mul_pos ha hd
  let z := saddlesBarCurve l
  let v := saddlesBarVelocity l
  have havoid (t : ℝ) : 1 + z t ≠ 0 ∧ 1 - z t ≠ 0 := saddles_barCurve_avoids l t hl hl'
  refine saddle_entry_bound hd
    (saddles_scaled_entry_barCurve ε r n' (y - k - 2 * (d : ℤ)) (p - (j : ℤ)) l hl hl')
    (saddle_integrable_reference true ε r n y p (saddles_barCurve_continuous l hl hl')
      (saddles_barVelocity_continuous l hl hl') havoid) (fun t => ?_) (hε n y p hX hH)
  change ‖deformWeight true ε r n' (y - k - 2 * (d : ℤ)) (p - (j : ℤ)) (z t) * v t‖ ≤ _
  rw [saddles_deformWeight_bar_shift ε r n n' d hn y p k (j : ℤ) (havoid t).1 (havoid t).2,
    show deformWeight true ε r n y p (z t) *
        ((1 + z t) ^ (k - (j : ℤ)) * (1 - z t ^ 2) ^ d) * v t =
      ((1 + z t) ^ (k - (j : ℤ)) * (1 - z t ^ 2) ^ d) *
        (deformWeight true ε r n y p (z t) * v t) by ac_rfl, norm_mul]
  exact mul_le_mul_of_nonneg_right (saddle_bar_multiplier ε a ha hl' t k hk j d) (norm_nonneg _)

theorem scaledDiscreteAiry_compact_decay (r : TASEP.Positive) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧ ∀ᶠ ε in positiveAtZero,
      ∀ (bar : Bool) (n : ℕ+) (y p : ℤ),
        |airySpatialCoord ε y p| ≤ R → |airyHeightCoord ε r n y p| ≤ R →
        ∀ j : ℕ, |scaledDiscreteAiry bar ε r n y (p - (j : ℤ))| ≤
          C * Real.exp (-d * Real.sqrt ε.val * j) := by
  have hr : 0 < r.val := r.property
  let a := 1 + 6 * (R + 1) / r.val
  have ha : 0 < a := by dsimp [a]; positivity
  have hlarge : 6 * (R + 1) ≤ r.val * a := by
    rw [show r.val * a = r.val + 6 * (R + 1) by dsimp [a]; field_simp]
    linarith only [hr]
  obtain ⟨CF, hCF, hF⟩ := scaledDiscreteAiry_free_shift_bound r R a hR ha hlarge
  obtain ⟨CB, hCB, hB⟩ := scaledDiscreteAiry_bar_shift_bound r R a hR ha
  refine ⟨max CF CB, a / 2, hCF.trans (le_max_left _ _), by positivity, ?_⟩
  filter_upwards [hF, hB] with ε hf hb
  intro bar n y p hX hH j
  cases bar
  · have h := hf n y p hX hH 0 j
    simp only [sub_zero, Int.cast_zero, mul_zero, min_self, max_self, add_zero, zero_sub] at h
    refine h.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_)
      (Real.exp_nonneg _) (hCF.trans (le_max_left _ _)))
    have hh : 0 ≤ a * Real.sqrt ε.val * (j : ℝ) := by positivity
    nlinarith only [hh]
  · have h := hb n y p hX hH 0 n (Nat.add_zero _) 0 le_rfl j
    simp only [Nat.cast_zero, Int.cast_zero, mul_zero, sub_zero, zero_sub] at h
    refine h.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_)
      (Real.exp_nonneg _) (hCB.trans (le_max_right _ _)))
    ring_nf
    rfl

end KPZDirectedLandscape.KPZFixedPoint
