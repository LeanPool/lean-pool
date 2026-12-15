/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-! Quadratic second differences imply the one-third intrinsic scale in the slope chart
(pl:3325–3327). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

private theorem third_taylor_remainder {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {t v : ℝ} (hv : v ≠ 0) :
    ∃ x ∈ uIcc t (t + v), g (t + v) - g t - deriv g t * v =
      iteratedDeriv 2 g x * v ^ 2 / 2 := by
  have ht : t ≠ t + v := by
    intro heq
    apply hv
    linarith only [heq]
  obtain ⟨x, hx, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) ht hg.contDiffOn
  have hdiff : derivWithin g (uIcc t (t + v)) t = deriv g t :=
    (hg.differentiable (by norm_num) t).derivWithin
      (uniqueDiffOn_uIcc ht t left_mem_uIcc)
  have htaylor : taylorWithinEval g 1 (uIcc t (t + v)) t (t + v) = g t + deriv g t * v := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval]
    norm_num [iteratedDerivWithin_one, hdiff, smul_eq_mul, mul_comm]
  refine ⟨x, Ioo_subset_Icc_self hx, ?_⟩
  rw [htaylor] at hrem
  norm_num [Nat.factorial] at hrem
  linarith only [hrem]

private theorem third_local_secondDiff (μ : PtNorm 1) (hg : ContDiff ℝ 2 (slopeCost μ))
    {c C : ℝ} (hc : 0 < c)
    (hcurv : ∀ t : ℝ, |t| ≤ 1 →
      c ≤ iteratedDeriv 2 (slopeCost μ) t ∧ iteratedDeriv 2 (slopeCost μ) t ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ δ →
      (c / 4) * u ^ 2 ≤ secondDiff μ t u ∧ secondDiff μ t u ≤ (C + c / 2) / 2 * u ^ 2 := by
  let D := iteratedDeriv 2 (slopeCost μ)
  have hD : Continuous D := hg.continuous_iteratedDeriv 2 le_rfl
  have hcont : UniformContinuousOn D (Icc (-2 : ℝ) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hD.continuousOn
  obtain ⟨ε, hε, hmod⟩ := Metric.uniformContinuousOn_iff.mp hcont (c / 2) (half_pos hc)
  let δ := min 1 (ε / 2)
  refine ⟨δ, lt_min zero_lt_one (half_pos hε), fun t ht => ?_⟩
  apply secondDiff_bounds_of_curvatureBounds μ t _ _ (deriv (slopeCost μ) t) δ
  intro v hv
  by_cases hv₀ : v = 0
  · simp [hv₀]
  obtain ⟨x, hx, heq⟩ := third_taylor_remainder hg (t := t) hv₀
  have hxt := abs_sub_left_of_mem_uIcc hx
  rw [add_sub_cancel_left] at hxt
  have hv₁ := hv.trans (min_le_left 1 (ε / 2))
  have hx₂ : x ∈ Icc (-2 : ℝ) 2 := by
    have := abs_le.mp (hxt.trans hv₁)
    have := abs_le.mp ht
    constructor <;> linarith
  have ht₂ : t ∈ Icc (-2 : ℝ) 2 := by
    have := abs_le.mp ht
    constructor <;> linarith
  have hdist : dist x t < ε := by
    rw [Real.dist_eq]
    exact (hxt.trans (hv.trans (min_le_right 1 (ε / 2)))).trans_lt (half_lt_self hε)
  have hclose := hmod x hx₂ t ht₂ hdist
  rw [Real.dist_eq] at hclose
  have hcl := abs_lt.mp hclose
  have hbounds := hcurv t ht
  have hl : c / 2 ≤ D x := by
    have hlower : c ≤ D t := hbounds.1
    linarith only [hcl.1, hlower]
  have hu : D x ≤ C + c / 2 := by
    have hupper : D t ≤ C := hbounds.2
    linarith only [hcl.2, hupper]
  rw [heq]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg v)],
    by linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg v)]⟩

private theorem third_scale_bounds_of_secondDiff (μ : PtNorm 1) {s t a b : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hlo : a * (scaleU μ s t) ^ 2 ≤ secondDiff μ t (scaleU μ s t))
    (hhi : secondDiff μ t (scaleU μ s t) ≤ b * (scaleU μ s t) ^ 2) :
    (1 / b) ^ ((1 : ℝ) / 3) * s ^ ((1 : ℝ) / 3) ≤ scaleR μ s t ∧
    scaleR μ s t ≤ (1 / a) ^ ((1 : ℝ) / 3) * s ^ ((1 : ℝ) / 3) := by
  let R := scaleR μ s t
  obtain ⟨hR, heq⟩ := FPPLattice.Provider.scaleR_spec μ hs t
  change 0 < R at hR
  change s * secondDiff μ t (R ^ 2 / s) = R at heq
  have hdiff : secondDiff μ t (R ^ 2 / s) = R / s :=
    (eq_div_iff hs.ne').mpr (by rwa [mul_comm])
  rw [scaleU, hdiff, div_pow] at hlo hhi
  have hcancel : (R / s) * s ^ 2 = s * R := by field_simp
  rw [← mul_div_assoc] at hlo hhi
  have hcubelo : (1 / b) * s ≤ R ^ 3 := by
    rw [div_mul_eq_mul_div, one_mul]
    apply (div_le_iff₀ hb).2
    have hh := (le_div_iff₀ (sq_pos_of_pos hs)).mp hhi
    rw [hcancel] at hh
    apply le_of_mul_le_mul_right ?_ hR
    calc
      s * R ≤ b * (R ^ 2) ^ 2 := hh
      _ = R ^ 3 * b * R := by ring
  have hcubehi : R ^ 3 ≤ (1 / a) * s := by
    rw [div_mul_eq_mul_div, one_mul]
    apply (le_div_iff₀ ha).2
    have hh := (div_le_iff₀ (sq_pos_of_pos hs)).mp hlo
    rw [hcancel] at hh
    apply le_of_mul_le_mul_right ?_ hR
    calc
      R ^ 3 * a * R = a * (R ^ 2) ^ 2 := by ring
      _ ≤ s * R := hh
  have hroot (x : ℝ) (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = x := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have hcoef (k : ℝ) (hk : 0 < k) :
      ((1 / k) ^ ((1 : ℝ) / 3) * s ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (1 / k) * s := by
    rw [mul_pow, hroot _ (by positivity), hroot _ hs.le]
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) hR.le (by decide : (3 : ℕ) ≠ 0)).mp
    rwa [hcoef b hb]
  · apply (pow_le_pow_iff_left₀ hR.le (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    rwa [hcoef a ha]

/-- j:third (pl:3325–3327), conditional on the published A-P3 curvature theorem. -/
theorem scaleR_oneThird_of_useful_of_inputs
    (h_contDiff_two_slopeCost_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
      (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
      (minWeight F = 0 → F {0} < 1 / 2) →
      (0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb) →
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
      IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
      ContDiff ℝ 2 (slopeCost μ) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        (∀ t : ℝ, |t| ≤ 1 → c ≤ iteratedDeriv 2 (slopeCost μ) t ∧ iteratedDeriv 2 (slopeCost μ) t ≤
          C) ∧
        ∃ γ K : ℝ≥0, 0 < γ ∧ HolderOnWith K γ (iteratedDeriv 2 (slopeCost μ)) (Set.Icc (-1) 1))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
      c * s ^ ((1 : ℝ) / 3) ≤ scaleR μ s t ∧ scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 3) := by
  obtain ⟨hg, c, C, hc, hC, hcurv, _⟩ :=
    h_contDiff_two_slopeCost_of_useful F hU.exp_moment hU.atom_zero hU.atom_min P hP μ hμ
  obtain ⟨δ, hδ, hquad⟩ := third_local_secondDiff μ hg hc hcurv
  obtain ⟨γ, M, hγ, hM, hsmall⟩ := scaleU_le_rpow_of_useful F hU P hP μ hμ
  obtain ⟨k, hk, hgrowth⟩ := scaleR_growth F hU P hP μ hμ 1 le_rfl
  have hlim : Tendsto (fun s : ℝ => M * s ^ (-γ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hγ)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ))
  let S := max 1 s₀
  let a := c / 4
  let b := (C + c / 2) / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hS : 1 ≤ S := le_max_left _ _
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  refine ⟨min ((1 / b) ^ ((1 : ℝ) / 3)) (k / S ^ ((1 : ℝ) / 3)),
    max ((1 / a) ^ ((1 : ℝ) / 3)) (Real.sqrt S * M),
    lt_min (by positivity) (by positivity),
    (show 0 < (1 / a) ^ ((1 : ℝ) / 3) by positivity).trans_le (le_max_left _ _), ?_⟩
  intro t ht s hs
  have hspos := zero_lt_one.trans_le hs
  have hs' : 0 ≤ s ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hspos.le _
  have ht' : |t| ≤ 5 / 4 := ht.trans (by norm_num)
  by_cases hlarge : S ≤ s
  · have hle : scaleU μ s t ≤ δ :=
      ((hsmall t ht').2 s hs).trans (hs₀ s ((le_max_right _ _).trans hlarge)).le
    have hpos : 0 < scaleU μ s t := by
      rw [scaleU]
      exact div_pos (sq_pos_of_pos (FPPLattice.Provider.scaleR_spec μ hspos t).1) hspos
    obtain ⟨hl, hh⟩ := hquad t ht _ hpos hle
    obtain ⟨hl', hh'⟩ := third_scale_bounds_of_secondDiff μ hspos ha hb hl hh
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hs').trans hl',
      hh'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs')⟩
  · have hS' : s ≤ S := le_of_not_ge hlarge
    have hpow : s ^ ((1 : ℝ) / 3) ≤ S ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow hspos.le hS' (by norm_num)
    have hquarter : 1 ≤ s ^ (1 / 4 : ℝ) := Real.one_le_rpow hs (by norm_num)
    have hthird : 1 ≤ s ^ ((1 : ℝ) / 3) := Real.one_le_rpow hs (by norm_num)
    have hupper := scaleR_le_sqrt_mul μ zero_lt_one hs t
    rw [div_one] at hupper
    constructor
    · calc
        _ ≤ (k / S ^ ((1 : ℝ) / 3)) * s ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hs'
        _ ≤ k := by
          calc
            _ ≤ (k / S ^ ((1 : ℝ) / 3)) * S ^ ((1 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
            _ = k := div_mul_cancel₀ _ (by positivity)
        _ ≤ k * s ^ (1 / 4 : ℝ) := le_mul_of_one_le_right hk.le hquarter
        _ ≤ scaleR μ s t := (hgrowth t ht 1 s le_rfl hs).2.2
    · calc
        scaleR μ s t ≤ Real.sqrt s * scaleR μ 1 t := hupper
        _ ≤ Real.sqrt S * M :=
          mul_le_mul (Real.sqrt_le_sqrt hS') (hsmall t ht').1
            (FPPLattice.Provider.scaleR_spec μ zero_lt_one t).1.le (Real.sqrt_nonneg _)
        _ ≤ max ((1 / a) ^ ((1 : ℝ) / 3)) (Real.sqrt S * M) := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hthird

end FPPCurvature
