/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Chart
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer from radial power bounds to length ratios (pl:2314–2320). -/

public section

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

private noncomputable def regScaleExponent (p : ℝ) : ℝ := (p - 1) / (2 * p - 1)

private theorem reg_scaleExponent_bounds {p P : ℝ} (hp : 1 < p) (hpP : p ≤ P) :
    0 < regScaleExponent p ∧ regScaleExponent p ≤ regScaleExponent P ∧
      regScaleExponent P < 1 / 2 := by
  have hp' : 0 < 2 * p - 1 := by linarith only [hp]
  have hP' : 0 < 2 * P - 1 := by linarith only [hp, hpP]
  unfold regScaleExponent
  refine ⟨div_pos (sub_pos.mpr hp) hp', (div_le_div_iff₀ hp' hP').mpr ?_, (div_lt_iff₀ hP').mpr ?_⟩
  · linarith only [hpP]
  · linarith only

/-- Solve either orientation of the power inequality obtained from the scale equation. -/
private theorem reg_scale_power_algebra {p c x y : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) :
    let a := c ^ (2 * p - 1)⁻¹
    let β := regScaleExponent p
    (c * (x / y ^ 2) ^ p ≤ x / y ↔ a * x ^ β ≤ y) ∧
    (x / y ≤ c * (x / y ^ 2) ^ p ↔ y ≤ a * x ^ β) := by
  let k := 2 * p - 1
  let a := c ^ k⁻¹
  let β := regScaleExponent p
  have hk : 0 < k := by dsimp only [k]; linarith only [hp]
  have hq : 0 < x / y ^ 2 := div_pos hx (pow_pos hy _)
  have hd : 0 < x / y := div_pos hx hy
  have hqpow := Real.rpow_pos_of_pos hq p
  have hq' := mul_pos hc hqpow
  have ha := Real.rpow_pos_of_pos hc k⁻¹
  have hxp := Real.rpow_pos_of_pos hx β
  have hz := mul_pos ha hxp
  have hlog :
      Real.log (c * (x / y ^ 2) ^ p) - Real.log (x / y) =
        k * (Real.log (a * x ^ β) - Real.log y) := by
    rw [Real.log_mul hc.ne' hqpow.ne', Real.log_rpow hq, Real.log_div hx.ne' (pow_pos hy _).ne',
      Real.log_pow, Real.log_div hx.ne' hy.ne', Real.log_mul ha.ne' hxp.ne', Real.log_rpow hx]
    rw [Real.log_rpow hc]
    have hβ : k * β = p - 1 := by
      unfold β regScaleExponent
      exact mul_div_cancel₀ _ (show 2 * p - 1 ≠ 0 from hk.ne')
    have hk' : k * k⁻¹ = 1 := mul_inv_cancel₀ hk.ne'
    simp only [mul_sub, mul_add, ← mul_assoc, hk', hβ, one_mul]
    dsimp only [k]
    push_cast
    ring
  change (_ ↔ a * x ^ β ≤ y) ∧ (_ ↔ y ≤ a * x ^ β)
  constructor
  · rw [← Real.log_le_log_iff hq' hd, ← Real.log_le_log_iff hz hy]
    constructor
    · intro h
      have hh := sub_nonpos.mpr h
      rw [hlog] at hh
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh hk)
    · intro h
      exact sub_nonpos.mp (hlog ▸ mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr h))
  · rw [← Real.log_le_log_iff hd hq', ← Real.log_le_log_iff hy hz]
    constructor
    · intro h
      have hh := sub_nonneg.mpr h
      rw [hlog] at hh
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hk).mp hh)
    · intro h
      exact sub_nonneg.mp (hlog ▸ mul_nonneg hk.le (sub_nonneg.mpr h))

private theorem reg_scaleR_powers_of_displacement (μ : PtNorm 1) {p P c C r s t U : ℝ}
    (hp : 1 < p) (hP : 1 < P) (hc : 0 < c) (hC : 0 < C) (hr : 0 < r) (hrs : r ≤ s)
    (hru : scaleR μ r t ^ 2 / r ≤ U)
    (hpower : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ U →
      c * (v / u) ^ p * secondDiff μ t u ≤ secondDiff μ t v ∧
      secondDiff μ t v ≤ C * (v / u) ^ P * secondDiff μ t u) :
    c ^ (2 * p - 1)⁻¹ * (s / r) ^ regScaleExponent p * scaleR μ r t ≤ scaleR μ s t ∧
    scaleR μ s t ≤ C ^ (2 * P - 1)⁻¹ * (s / r) ^ regScaleExponent P * scaleR μ r t := by
  let Rr := scaleR μ r t
  let Rs := scaleR μ s t
  let ur := Rr ^ 2 / r
  let us := Rs ^ 2 / s
  have hs := hr.trans_le hrs
  obtain ⟨hRr, heqr⟩ := Provider.scaleR_spec μ hr t
  obtain ⟨hRs, heqs⟩ := Provider.scaleR_spec μ hs t
  change 0 < Rr at hRr
  change 0 < Rs at hRs
  have hUr : secondDiff μ t ur = Rr / r := (eq_div_iff hr.ne').mpr (by simpa only [mul_comm] using
    heqr)
  have hUs : secondDiff μ t us = Rs / s := (eq_div_iff hs.ne').mpr (by simpa only [mul_comm] using
    heqs)
  have husing : us ≤ ur := by
    have hh := pow_le_pow_left₀ hRs.le (scaleR_le_sqrt_mul μ hr hrs t) 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg hs.le hr.le)] at hh
    change Rs ^ 2 ≤ s / r * Rr ^ 2 at hh
    change Rs ^ 2 / s ≤ Rr ^ 2 / r
    rw [div_le_iff₀ hs]
    calc
      Rs ^ 2 ≤ s / r * Rr ^ 2 := hh
      _ = (Rr ^ 2 / r) * s := by ring
  have hus : 0 < us := by positivity
  obtain ⟨hl, hh⟩ := hpower us ur hus husing hru
  have hx := div_pos hs hr
  have hy := div_pos hRs hRr
  have hdu : 0 < secondDiff μ t us := hUs ▸ div_pos hRs hs
  rw [← le_div_iff₀ hdu] at hl
  rw [← div_le_iff₀ hdu] at hh
  have hratio : secondDiff μ t ur / secondDiff μ t us = (s / r) / (Rs / Rr) := by
    rw [hUr, hUs]
    field_simp [hr.ne', hs.ne', hRs.ne', hRr.ne']
  have huRatio : ur / us = (s / r) / (Rs / Rr) ^ 2 := by
    dsimp only [ur, us]
    field_simp [hr.ne', hs.ne', hRs.ne', hRr.ne']
  rw [hratio, huRatio] at hl hh
  exact ⟨(le_div_iff₀ hRr).mp ((reg_scale_power_algebra hp hc hx hy).1.mp hl),
    (div_le_iff₀ hRr).mp ((reg_scale_power_algebra hP hC hx hy).2.mp hh)⟩

/-- Split the length comparison at the cutoff clamped to `[r, s]`. On the
initial segment, monotonicity and the square-root bound control the scale.
On the final segment, either the large-length bounds apply or its length
ratio equals one. -/
private theorem reg_scaleR_powers_extend (μ : PtNorm 1) {α β c C L : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c) (hL : 1 ≤ L)
    (htail : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r s : ℝ, L ≤ r → r ≤ s →
      c * (s / r) ^ α * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ C * (s / r) ^ β * scaleR μ r t) :
    ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c' * (s / r) ^ α * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ C' * (s / r) ^ β * scaleR μ r t := by
  have hLpos := zero_lt_one.trans_le hL
  let c₀ := min 1 c
  let C₀ := max 1 C
  have hc₀ : 0 < c₀ := lt_min zero_lt_one hc
  have hC₀ : 0 < C₀ := zero_lt_one.trans_le (le_max_left ..)
  have hLα := Real.rpow_pos_of_pos hLpos α
  have hLsq := Real.sqrt_pos.mpr hLpos
  refine ⟨c₀ / L ^ α, C₀ * Real.sqrt L, div_pos hc₀ hLα, mul_pos hC₀ hLsq, ?_⟩
  intro t ht r s hr hrs
  let q := min s (max r L)
  have hrq : r ≤ q := le_min hrs (le_max_left ..)
  have hqs : q ≤ s := min_le_left ..
  have hrpos := zero_lt_one.trans_le hr
  have hqpos := hrpos.trans_le hrq
  have hspos := hqpos.trans_le hqs
  have hRr := (Provider.scaleR_spec μ hrpos t).1
  have hRq := (Provider.scaleR_spec μ hqpos t).1
  have hsq := div_pos hspos hqpos
  have hqr := div_pos hqpos hrpos
  have hqrL : q / r ≤ L := by
    by_cases h : L ≤ r
    · have hq : q = r := by dsimp only [q]; rw [max_eq_left h, min_eq_right hrs]
      rwa [hq, div_self hrpos.ne']
    · exact (div_le_self hqpos.le hr).trans ((min_le_right s (max r L)).trans_eq (max_eq_right
    (le_of_not_ge h)))
  have hshort : scaleR μ q t ≤ Real.sqrt L * scaleR μ r t :=
    (scaleR_le_sqrt_mul μ hrpos hrq t).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hqrL) hRr.le)
  have hlong : c₀ * (s / q) ^ α * scaleR μ q t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ C₀ * (s / q) ^ β * scaleR μ q t := by
    by_cases h : L ≤ q
    · obtain ⟨hl, hh⟩ := htail t ht q s h hqs
      exact ⟨(mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right 1 c) (Real.rpow_nonneg hsq.le _)) hRq.le).trans
        hl,
        hh.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.rpow_nonneg hsq.le _)) hRq.le)⟩
    · have hsL : s < L := lt_of_not_ge (fun h' => h (le_min h' (le_max_right r L)))
      have heq : q = s := min_eq_left (hsL.le.trans (le_max_right r L))
      simp only [← heq, div_self hqpos.ne', Real.one_rpow, mul_one]
      exact ⟨mul_le_of_le_one_left hRq.le (min_le_left 1 c),
        le_mul_of_one_le_left hRq.le (le_max_left 1 C)⟩
  have hprod : s / r = (s / q) * (q / r) := by field_simp [hrpos.ne', hqpos.ne']
  have hsmallα : (q / r) ^ α / L ^ α ≤ 1 :=
    (div_le_one hLα).mpr (Real.rpow_le_rpow hqr.le hqrL hα.le)
  have hlargeβ : (s / q) ^ β ≤ (s / r) ^ β :=
    Real.rpow_le_rpow hsq.le (div_le_div_of_nonneg_left hspos.le hrpos hrq) hβ.le
  constructor
  · calc
      c₀ / L ^ α * (s / r) ^ α * scaleR μ r t =
          c₀ * (s / q) ^ α * ((q / r) ^ α / L ^ α * scaleR μ r t) := by
            rw [hprod, Real.mul_rpow hsq.le hqr.le]
            ring
      _ ≤ c₀ * (s / q) ^ α * scaleR μ q t := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left hRr.le hsmallα).trans (scaleR_mono μ hrpos hrq t)) (by positivity)
      _ ≤ scaleR μ s t := hlong.1
  · calc
      scaleR μ s t ≤ C₀ * (s / q) ^ β * scaleR μ q t := hlong.2
      _ ≤ C₀ * (s / r) ^ β * (Real.sqrt L * scaleR μ r t) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hlargeβ hC₀.le) hshort hRq.le (by positivity)
      _ = C₀ * Real.sqrt L * (s / r) ^ β * scaleR μ r t := by ring

/-- The second difference grows at least linearly away from zero. -/
theorem profileScale_secondDiff_le_ratio_mul (μ : PtNorm 1) (t : ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (hxy : x ≤ y) :
    secondDiff μ t x ≤ (x / y) * secondDiff μ t y := by
  have ha := div_nonneg hx hy.le
  have hb := sub_nonneg.mpr ((div_le_one hy).2 hxy)
  have h := (secondDiff_convexOn μ t).2 (mem_univ y) (mem_univ (0 : ℝ)) ha hb (by ring)
  simpa only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hy.ne',
    secondDiff_zero_right] using h

/-- A fixed positive radius has uniformly positive cost on the closed chart. -/
theorem profileScale_exists_secondDiff_lower (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) (U : ℝ)
    (hpos : ∀ t : ℝ, |t| ≤ 5 / 4 → 0 < secondDiff μ t U) :
    ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → m ≤ secondDiff μ t U := by
  have hg := hd.continuous
  have hc : Continuous (fun t => secondDiff μ t U) := by
    unfold secondDiff
    fun_prop
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (-(5 / 4) : ℝ) (5 / 4)).Nonempty from ⟨0, by norm_num⟩) hc.continuousOn
  exact ⟨_, hpos t (abs_le.mpr ht), fun x hx => hmin (abs_le.mp hx)⟩

/-- The scale equation and a positive cost at a fixed radius give a uniform cutoff. -/
theorem profileScale_exists_scaleU_le (μ : PtNorm 1) {U m : ℝ} (hU : 0 < U)
    (hm : 0 < m) (hmin : ∀ t : ℝ, |t| ≤ 5 / 4 → m ≤ secondDiff μ t U) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, L ≤ s → scaleU μ s t ≤ U := by
  refine ⟨max 1 (2 * U / m ^ 2), le_max_left .., ?_⟩
  intro t ht s hs
  have hs₁ := (le_max_left 1 (2 * U / m ^ 2)).trans hs
  have hspos : 0 < s := zero_lt_one.trans_le hs₁
  let u := scaleU μ s t
  let d := secondDiff μ t u
  have hu : 0 < u := scaleU_pos μ hspos t
  have hd : 0 ≤ d := secondDiff_nonneg μ t u
  have heq : s * d ^ 2 = u := by
    have h := congrArg (fun x : ℝ => x ^ 2) (mul_secondDiff_scaleU μ hspos t)
    change (s * d) ^ 2 = _ at h
    change s * d ^ 2 = scaleR μ s t ^ 2 / s
    apply (eq_div_iff hspos.ne').mpr
    linear_combination h
  by_contra! h
  change U < u at h
  have hlow : m * u ≤ d * U := by
    have hsec := profileScale_secondDiff_le_ratio_mul μ t hU.le hu h.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hu] at hsec
    exact (mul_le_mul_of_nonneg_right (hmin t ht) hu.le).trans (hsec.trans_eq (mul_comm U d))
  have hsbound : 2 * U ≤ s * m ^ 2 := (div_le_iff₀ (sq_pos_of_pos hm)).mp
    ((le_max_right 1 _).trans hs)
  have hsq := pow_le_pow_left₀ (mul_nonneg hm.le hu.le) hlow 2
  have hc := mul_le_mul_of_nonneg_left hsq hspos.le
  have hc' : (s * m ^ 2) * u ^ 2 ≤ u * U ^ 2 := by
    calc
      _ = s * (m * u) ^ 2 := by ring
      _ ≤ s * (d * U) ^ 2 := hc
      _ = _ := by rw [mul_pow, ← mul_assoc, heq]
  have hfinal := (mul_le_mul_of_nonneg_right hsbound (sq_nonneg u)).trans hc'
  have huU : U ^ 2 < 2 * U * u := by nlinarith [mul_pos hU (sub_pos.mpr h)]
  nlinarith [mul_pos hu (sub_pos.mpr huU)]

/-- d:scale, including both tangent comparisons and the polynomial length ratios (pl:2302–2320). -/
theorem tangent_secondDiff_scaleR_powers_of_useful_of_inputs
    (h_slopeCost_deriv_adjacent_doubling_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    Differentiable ℝ (slopeCost μ) ∧ Continuous (deriv (slopeCost μ)) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t u : ℝ, 0 < u → -(3 / 2 : ℝ) ≤ t - u → t + u ≤ 3 / 2 →
      0 < deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u) ∧
      0 < deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t ∧
      deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u) ≤
        C * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t) ∧
      deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t ≤
        C * (deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u)))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ p₀ p₁ β₀ β₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 1 / 10 ≤ β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
      0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 →
        (∀ u : ℝ, 0 < u → u ≤ u₀ →
          0 < secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧
          regTangent μ t (deriv (slopeCost μ) t) u ≤ C * secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u) ∧
          regTangent μ t (deriv (slopeCost μ) t) (-u) ≤ C * secondDiff μ t u ∧
          c * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u))) ≤
            secondDiff μ t u ∧
          secondDiff μ t u ≤
            C * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u)))) ∧
        (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
          c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
          secondDiff μ t v ≤ C * (v / u) ^ p₁ * secondDiff μ t u) ∧
        (∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t) := by
  obtain ⟨hd, _, K, hK, hadj⟩ := h_slopeCost_deriv_adjacent_doubling_of_useful F hU P hP μ hμ
  obtain ⟨p, Q, a, c, C, hp, hpQ, ha, hc, hC, hchart⟩ :=
    profileScale_secondDiff_bounds_of_adjacent μ hd hK hadj
  have hchart' : ∀ t : ℝ, |t| ≤ 5 / 4 → |t| ≤ 11 / 8 := fun _ ht => ht.trans (by norm_num)
  have hU₀ : 0 < (1 / 16 : ℝ) := by norm_num
  obtain ⟨m, hm, hmin⟩ := profileScale_exists_secondDiff_lower μ hd (1 / 16)
    (fun t ht => ((hchart t (hchart' t ht)).1 _ hU₀ le_rfl).1)
  obtain ⟨L, hL, hcut⟩ := profileScale_exists_scaleU_le μ hU₀ hm hmin
  obtain ⟨hβ₀, hβ, hβ₁⟩ := reg_scaleExponent_bounds hp hpQ
  obtain ⟨c', C', hc', hC', hscale⟩ := reg_scaleR_powers_extend μ hβ₀ (hβ₀.trans_le hβ)
    (Real.rpow_pos_of_pos hc _) hL
    (fun t ht r s hr hrs => reg_scaleR_powers_of_displacement μ hp (hp.trans_le hpQ) hc hC
      (zero_lt_one.trans_le (hL.trans hr)) hrs (hcut t ht r hr) (hchart t (hchart' t ht)).2)
  obtain ⟨cG, hcG, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ 2 (by norm_num)
  let c₀ := min a (min c (min c' cG))
  let C₀ := max 2 (max C C')
  let β₀ := max (1 / 10) (regScaleExponent p)
  let β₁ := max (1 / 10) (regScaleExponent Q)
  have hc₀a : c₀ ≤ a := min_le_left ..
  have hc₀c : c₀ ≤ c := (min_le_right ..).trans (min_le_left ..)
  have hc₀min : c₀ ≤ min c' cG := (min_le_right ..).trans (min_le_right ..)
  have hC₀C : C ≤ C₀ := (le_max_left C C').trans (le_max_right ..)
  have hC₀C' : C' ≤ C₀ := (le_max_right C C').trans (le_max_right ..)
  refine ⟨p, Q, β₀, β₁, c₀, C₀, 1 / 16, hp, hpQ, le_max_left .., max_le_max le_rfl hβ,
    max_lt (by norm_num) hβ₁, lt_min ha (lt_min hc (lt_min hc' hcG)),
    hC'.trans_le hC₀C', hU₀, ?_⟩
  intro t ht
  obtain ⟨htangent, hpower⟩ := hchart t (hchart' t ht)
  refine ⟨?_, ?_, ?_⟩
  · intro u hu hu'
    obtain ⟨hdpos, hl, hh, hl', hh', hm, hm'⟩ := htangent u hu hu'
    have h := mul_le_mul_of_nonneg_right hc₀a hdpos.le
    have h₂ := mul_le_mul_of_nonneg_right (le_max_left 2 (max C C')) hdpos.le
    have hmass := (secondDiff_nonneg μ t u).trans hm'
    exact ⟨hdpos, h.trans hl, hh.trans h₂, h.trans hl', hh'.trans h₂,
      (mul_le_mul_of_nonneg_right hc₀a hmass).trans hm,
      hm'.trans (le_mul_of_one_le_left hmass ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left ..)))⟩
  · intro u v hu huv hv'
    obtain ⟨hl, hh⟩ := hpower u v hu huv hv'
    have hnon := secondDiff_nonneg μ t u
    have hratio : 0 ≤ v / u := div_nonneg (hu.trans_le huv).le hu.le
    exact ⟨(mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc₀c (Real.rpow_nonneg hratio _)) hnon).trans hl,
      hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₀C (Real.rpow_nonneg hratio _)) hnon)⟩
  · intro r s hr hrs
    obtain ⟨hl, hh⟩ := hscale t ht r s hr hrs
    have hg := (hgrowth t (ht.trans (by norm_num)) r s hr hrs).1
    have hrpos := zero_lt_one.trans_le hr
    have hRr := (Provider.scaleR_spec μ hrpos t).1.le
    have hratio := (one_le_div₀ hrpos).mpr hrs
    have hratio₀ : 0 ≤ s / r := zero_le_one.trans hratio
    constructor
    · rcases le_total (1 / 10 : ℝ) (regScaleExponent p) with h | h
      · change c₀ * (s / r) ^ max (1 / 10) (regScaleExponent p) * scaleR μ r t ≤ _
        rw [max_eq_right h]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hc₀min.trans (min_le_left ..)) (Real.rpow_nonneg hratio₀ _))
          hRr).trans hl
      · change c₀ * (s / r) ^ max (1 / 10) (regScaleExponent p) * scaleR μ r t ≤ _
        rw [max_eq_left h]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hc₀min.trans (min_le_right ..)) (Real.rpow_nonneg hratio₀ _))
          hRr).trans hg
    · exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hC₀C' (Real.rpow_le_rpow_of_exponent_le hratio (le_max_right ..))
          (Real.rpow_nonneg hratio₀ _) (hC'.le.trans hC₀C')) hRr)

end FPPCurvature
