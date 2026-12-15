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
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two-half Jensen gap and displacement contraction (pl:3662–3688). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem abs_div_eq_normalized_mul_scaleU (μ : PtNorm 1) {s : ℝ} (hs : 0 < s)
    (t w : ℝ) :
    |w / s| = (|w| / scaleW μ s t) * scaleU μ s t := by
  rw [abs_div, abs_of_pos hs]
  change |w| / s = (|w| / (scaleR μ s t ^ 2)) * (scaleR μ s t ^ 2 / s)
  field_simp [hs.ne', (FPPLattice.Provider.scaleR_spec μ hs t).1.ne']

private theorem contraction_slope_bounds {a b d q : ℝ} (ha : |a| = d)
    (hq : q ≤ 1) (hm : |(a + b) / 2| ≤ q * d) :
    |(a + b) / 2| ≤ d ∧ |b| ≤ 3 * d ∧ 2 * (1 - q) * d ≤ |a - b| := by
  have hd : 0 ≤ d := ha ▸ abs_nonneg a
  have hm' := hm.trans (mul_le_of_le_one_left hd hq)
  refine ⟨hm', ?_, ?_⟩
  · calc
      |b| = |2 * ((a + b) / 2) - a| := by congr 1; ring
      _ ≤ |2 * ((a + b) / 2)| + |a| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (2 * ((a + b) / 2)) (-a)
      _ ≤ 3 * d := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ha]
        linarith only [hm']
  · have hdiff : |a - b| = 2 * |a - (a + b) / 2| := by
      rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← abs_mul]
      congr 1
      ring
    rw [hdiff]
    have h := abs_sub_abs_le_abs_sub a ((a + b) / 2)
    rw [ha] at h
    linarith only [h, hm]

private theorem contraction_average_bound (μ : PtNorm 1) {t l w₁ w₂ ρ₁ ρ₂ : ℝ}
    (hl : 0 < l) (hρ₂ : 0 < ρ₂)
    (hshrink : scaleU μ (2 * l) t ≤ ρ₁ * scaleU μ l t)
    (hX : ρ₂ * (|w₁ + w₂| / scaleW μ (2 * l) t) ≤ |w₁| / scaleW μ l t) :
    |(w₁ / l + w₂ / l) / 2| ≤ (ρ₁ / ρ₂) * |w₁ / l| := by
  have h2l : 0 < 2 * l := by positivity
  have havg : (w₁ / l + w₂ / l) / 2 = (w₁ + w₂) / (2 * l) := by
    field_simp [hl.ne']
  rw [havg, abs_div_eq_normalized_mul_scaleU μ h2l t (w₁ + w₂),
    abs_div_eq_normalized_mul_scaleU μ hl t w₁]
  have hnorm := (le_div_iff₀' hρ₂).mpr hX
  calc
    _ ≤ (|w₁ + w₂| / scaleW μ (2 * l) t) * (ρ₁ * scaleU μ l t) :=
      mul_le_mul_of_nonneg_left hshrink (div_nonneg (abs_nonneg _) (scaleW_pos μ h2l t).le)
    _ = ρ₁ * ((|w₁ + w₂| / scaleW μ (2 * l) t) * scaleU μ l t) := by ring
    _ ≤ (ρ₁ / ρ₂) * (|w₁| / scaleW μ l t * scaleU μ l t) := by
      have hρ₁ : 0 ≤ ρ₁ := nonneg_of_mul_nonneg_left
        ((scaleU_pos μ h2l t).le.trans hshrink) (scaleU_pos μ hl t)
      calc
        _ ≤ ρ₁ * ((|w₁| / scaleW μ l t / ρ₂) * scaleU μ l t) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hnorm (scaleU_pos μ hl t).le) hρ₁
        _ = _ := by ring

private theorem profileK_two_half_gap_eq (μ : PtNorm 1) (t l w₁ w₂ : ℝ) (hl : 0 < l) :
    profileK μ t l w₁ + profileK μ t l w₂ - profileK μ t (2 * l) (w₁ + w₂) =
      l * slopeCost μ (t + w₁ / l) + ((2 * l) - l) * slopeCost μ (t + w₂ / l) -
        (2 * l) * slopeCost μ
          ((l * (t + w₁ / l) + ((2 * l) - l) * (t + w₂ / l)) / (2 * l)) := by
  have h2l : 0 < 2 * l := by positivity
  rw [profileK_eq μ t hl.ne', profileK_eq μ t hl.ne', profileK_eq μ t h2l.ne']
  have havg : (l * (t + w₁ / l) + (2 * l - l) * (t + w₂ / l)) / (2 * l) =
      t + (w₁ + w₂) / (2 * l) := by
    field_simp
    ring
  rw [havg]
  ring

/-- The two equal-length profile costs have a positive Jensen gap (l:jensen). -/
theorem profileK_contract_of_inputs
    (h_slopeCost_jensen_gap_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (δ C₀ : ℝ) (_hδ : 0 < δ) (_hC₀ : 1 ≤ C₀),
    ∃ c₁ c₀ : ℝ, 0 < c₁ ∧ 0 < c₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l l' b a₁ a₂ : ℝ, 1 ≤ l →
      2 * l ≤ l' → l' ≤ 4 * l → 1 ≤ b → b * scaleU μ l t ≤ c₀ →
      δ * b * scaleU μ l t ≤ |a₁ - a₂| → |a₁ - t| ≤ C₀ * b * scaleU μ l t →
      |a₂ - t| ≤ C₀ * b * scaleU μ l t →
      c₁ * profileE μ t l b ≤
        l * slopeCost μ a₁ + (l' - l) * slopeCost μ a₂ -
          l' * slopeCost μ ((l * a₁ + (l' - l) * a₂) / l'))
    (h_scaleU_shrink_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ ρ₁ s₀ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ 1 ≤ s₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s s' : ℝ, s₀ ≤ s →
      2 * s ≤ s' → scaleU μ s' t ≤ ρ₁ * scaleU μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ ∀ ρ₂ : ℝ, ρ₁ < ρ₂ → ρ₂ < 1 → ∃ u₀ c₄ l₀ : ℝ,
      0 < u₀ ∧ 0 < c₄ ∧ 0 < l₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l : ℝ, l₀ ≤ l → ∀ w₁ w₂ : ℝ,
        |w₁| ≤ u₀ * l → |w₂| ≤ u₀ * l → 1 ≤ |w₁| / scaleW μ l t →
        ρ₂ * (|w₁ + w₂| / scaleW μ (2 * l) t) ≤ |w₁| / scaleW μ l t →
          c₄ * profileE μ t l (|w₁| / scaleW μ l t) ≤
            profileK μ t l w₁ + profileK μ t l w₂ - profileK μ t (2 * l) (w₁ + w₂) := by
  obtain ⟨ρ₁, s₀, hρ₁, hρ₁', hs₀, hshrink⟩ := h_scaleU_shrink_of_useful F hU P hP μ hμ
  refine ⟨ρ₁, hρ₁, hρ₁', ?_⟩
  intro ρ₂ hρ₁₂ _
  have hρ₂ := hρ₁.trans hρ₁₂
  have hratio : ρ₁ / ρ₂ < 1 := (div_lt_one hρ₂).2 hρ₁₂
  obtain ⟨c₄, u₀, hc₄, hu₀, hjensen⟩ :=
    h_slopeCost_jensen_gap_of_useful F hU P hP μ hμ (2 * (1 - ρ₁ / ρ₂)) 3
      (by linarith only [hratio]) (by norm_num)
  refine ⟨u₀, c₄, s₀, hu₀, hc₄, zero_lt_one.trans_le hs₀, ?_⟩
  intro t ht l hl w₁ w₂ hw₁ _ hX hX'
  have hl₁ := hs₀.trans hl
  have hlpos := zero_lt_one.trans_le hl₁
  have hnorm := abs_div_eq_normalized_mul_scaleU μ hlpos t w₁
  have havg := contraction_average_bound μ hlpos hρ₂ (hshrink t ht l (2 * l) hl le_rfl) hX'
  rw [hnorm] at havg
  obtain ⟨_, hw₂, hsep⟩ := contraction_slope_bounds hnorm hratio.le havg
  have hwsmall : |w₁| / scaleW μ l t * scaleU μ l t ≤ u₀ := by
    rwa [← hnorm, abs_div, abs_of_pos hlpos, div_le_iff₀ hlpos]
  -- The affine tangent terms cancel between the two halves and the whole.
  rw [profileK_two_half_gap_eq μ t l w₁ w₂ hlpos]
  refine hjensen t ht l (2 * l) (|w₁| / scaleW μ l t) (t + w₁ / l) (t + w₂ / l)
    hl₁ le_rfl (by linarith only [hlpos]) hX hwsmall ?_ ?_ ?_
  · rw [show t + w₁ / l - (t + w₂ / l) = w₁ / l - w₂ / l by ring, mul_assoc]
    exact hsep
  · rw [add_sub_cancel_left, mul_assoc, ← hnorm]
    linarith only [abs_nonneg (w₁ / l)]
  · rw [add_sub_cancel_left, mul_assoc]
    exact hw₂

private theorem regTangent_le_mul_secondDiff_abs (μ : PtNorm 1) (t D u₀ : ℝ)
    (h : ∀ u : ℝ, 0 < u → u ≤ u₀ →
      regTangent μ t (deriv (slopeCost μ) t) u ≤ D * secondDiff μ t u ∧
      regTangent μ t (deriv (slopeCost μ) t) (-u) ≤ D * secondDiff μ t u)
    {z : ℝ} (hz : |z| ≤ u₀) :
    regTangent μ t (deriv (slopeCost μ) t) z ≤ D * secondDiff μ t |z| := by
  rcases lt_trichotomy z 0 with hn | rfl | hp
  · have hneg := (h |z| (abs_pos.mpr hn.ne) hz).2
    rwa [show -|z| = z by rw [abs_of_neg hn, neg_neg]] at hneg
  · simp only [regTangent, add_zero, sub_self, mul_zero, abs_zero, secondDiff_zero_right]
    exact le_rfl
  · rw [abs_of_pos hp] at hz ⊢
    exact (h z hp hz).1

private theorem contraction_error_absorb {ε M c₄ e K₁ K₂ K₃ A₁ A₂ E₁ E₂ E₃ b : ℝ}
    (hε : 0 ≤ ε) (hεM : ε * (4 * M) ≤ c₄ / 2) (he : 0 ≤ e)
    (hgap : c₄ * e ≤ K₁ + K₂ - K₃) (hK : K₁ + K₂ + K₃ ≤ 4 * M * e)
    (hA₁ : (1 - ε) * K₁ - E₁ ≤ A₁) (hA₂ : (1 - ε) * K₂ - E₂ ≤ A₂)
    (hA₃ : A₁ + A₂ ≤ (1 + ε) * K₃ + E₃ + b) :
    c₄ / 2 * e ≤ b + E₁ + E₂ + E₃ := by
  have herr := (mul_le_mul_of_nonneg_left hK hε).trans
    (show ε * (4 * M * e) ≤ c₄ / 2 * e by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hεM he)
  linarith only [hgap, hA₁, hA₂, hA₃, herr]

/-- Displacement contraction from the two lower tests and one upper test (l:iterate). -/
theorem displacement_iterate_of_inputs
    (h_slopeCost_jensen_gap_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (δ C₀ : ℝ) (_hδ : 0 < δ) (_hC₀ : 1 ≤ C₀),
    ∃ c₁ c₀ : ℝ, 0 < c₁ ∧ 0 < c₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l l' b a₁ a₂ : ℝ, 1 ≤ l →
      2 * l ≤ l' → l' ≤ 4 * l → 1 ≤ b → b * scaleU μ l t ≤ c₀ →
      δ * b * scaleU μ l t ≤ |a₁ - a₂| → |a₁ - t| ≤ C₀ * b * scaleU μ l t →
      |a₂ - t| ≤ C₀ * b * scaleU μ l t →
      c₁ * profileE μ t l b ≤
        l * slopeCost μ a₁ + (l' - l) * slopeCost μ a₂ -
          l' * slopeCost μ ((l * a₁ + (l' - l) * a₂) / l'))
    (h_scaleU_shrink_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ ρ₁ s₀ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ 1 ≤ s₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s s' : ℝ, s₀ ≤ s →
      2 * s ≤ s' → scaleU μ s' t ≤ ρ₁ * scaleU μ s t)
    (h_profileE_profileK_bounds_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
        (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
          c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
          profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
        (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
          profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t))
    (h_tangent_secondDiff_scaleR_powers_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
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
          scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ ∀ ρ₂ : ℝ, ρ₁ < ρ₂ → ρ₂ < 1 → ∃ u₀ ε₂ : ℝ, 0 < u₀ ∧ 0 < ε₂ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₂ → ∃ C l₀ : ℝ, 0 < C ∧ 0 < l₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l : ℝ, l₀ ≤ l → ∀ w₁ w₂ A₁ A₂ E₁ E₂ E₃ b : ℝ,
        0 ≤ E₁ → 0 ≤ E₂ → 0 ≤ E₃ → 0 ≤ b → |w₁| ≤ u₀ * l → |w₂| ≤ u₀ * l →
        (1 - ε) * profileK μ t l w₁ - E₁ ≤ A₁ → (1 - ε) * profileK μ t l w₂ - E₂ ≤ A₂ →
        A₁ + A₂ ≤ (1 + ε) * profileK μ t (2 * l) (w₁ + w₂) + E₃ + b →
          |w₁| / scaleW μ l t ≤ ρ₂ * (|w₁ + w₂| / scaleW μ (2 * l) t) +
            C * (1 + (b + E₁ + E₂ + E₃) / scaleR μ l t) := by
  obtain ⟨ρ₁, hρ₁, hρ₁', hcontract⟩ :=
    profileK_contract_of_inputs h_slopeCost_jensen_gap_of_useful h_scaleU_shrink_of_useful
      F hU P hP μ hμ
  obtain ⟨r, s₀, _, hr', hs₀, hshrink⟩ := h_scaleU_shrink_of_useful F hU P hP μ hμ
  obtain ⟨p, _, c, _, uP, hp, _, hc, _, huP, hprofile⟩ :=
    h_profileE_profileK_bounds_of_useful F hU P hP μ hμ
  obtain ⟨_, q, _, _, _, D, uD, _, _, _, _, _, _, hD, huD, hpower⟩ :=
    h_tangent_secondDiff_scaleR_powers_of_useful F hU P hP μ hμ
  refine ⟨max ρ₁ r, hρ₁.trans_le (le_max_left ..), max_lt hρ₁' hr', ?_⟩
  intro ρ₂ hρ₁₂ hρ₂'
  have hρ₂ := hρ₁.trans ((le_max_left ρ₁ r).trans_lt hρ₁₂)
  have hratio : r / ρ₂ ≤ 1 := (div_le_one hρ₂).2 ((le_max_right ρ₁ r).trans hρ₁₂.le)
  obtain ⟨uJ, c₄, lJ, huJ, hc₄, _, hgap⟩ :=
    hcontract ρ₂ ((le_max_left ρ₁ r).trans_lt hρ₁₂) hρ₂'
  let u := min uJ (min uP (uD / 3))
  have hu : 0 < u := lt_min huJ (lt_min huP (by positivity))
  let M := D * (D * (3 : ℝ) ^ q)
  have hM : 0 < M := mul_pos hD (mul_pos hD (Real.rpow_pos_of_pos (by norm_num) _))
  refine ⟨u, c₄ / (8 * M), hu, by positivity, ?_⟩
  intro ε hε hε'
  let L := max lJ s₀
  let C := max 1 (2 / (c₄ * c))
  have hL₁ := hs₀.trans (le_max_right lJ s₀)
  have hC₁ : 1 ≤ C := le_max_left ..
  have hC := zero_lt_one.trans_le hC₁
  refine ⟨C, L, hC, zero_lt_one.trans_le hL₁, ?_⟩
  intro t ht l hl w₁ w₂ A₁ A₂ E₁ E₂ E₃ b hE₁ hE₂ hE₃ hb hw₁ hw₂ hA₁ hA₂ hA₃
  have hl₁ := hL₁.trans hl
  have hlpos := zero_lt_one.trans_le hl₁
  have h2l : 0 < 2 * l := by positivity
  have hQ : 0 < scaleR μ l t := (FPPLattice.Provider.scaleR_spec μ hlpos t).1
  let X := |w₁| / scaleW μ l t
  let Y := |w₁ + w₂| / scaleW μ (2 * l) t
  let E := b + E₁ + E₂ + E₃
  have hEn : 0 ≤ E := by dsimp [E]; linarith only [hE₁, hE₂, hE₃, hb]
  have hY : 0 ≤ ρ₂ * Y :=
    mul_nonneg hρ₂.le (div_nonneg (abs_nonneg _) (scaleW_pos μ h2l t).le)
  have hCerr : C ≤ C * (1 + E / scaleR μ l t) := by
    rw [mul_add, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg hC.le (div_nonneg hEn hQ.le))
  change X ≤ ρ₂ * Y + C * (1 + E / scaleR μ l t)
  by_cases hX : 1 ≤ X
  · by_cases hXY : ρ₂ * Y ≤ X
    · have hJ := hgap t ht l ((le_max_left lJ s₀).trans hl) w₁ w₂
        (hw₁.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hlpos.le))
        (hw₂.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hlpos.le)) hX hXY
      let d := |w₁ / l|
      have hd_eq : d = X * scaleU μ l t := abs_div_eq_normalized_mul_scaleU μ hlpos t w₁
      have hd : 0 < d := hd_eq ▸ mul_pos (zero_lt_one.trans_le hX) (scaleU_pos μ hlpos t)
      have hdu : d ≤ u := by
        dsimp only [d]
        rwa [abs_div, abs_of_pos hlpos, div_le_iff₀ hlpos]
      have h3d : 3 * d ≤ uD := by
        have h := hdu.trans ((min_le_right ..).trans (min_le_right uP (uD / 3)))
        linarith only [h]
      have hE := ((hprofile t ht l hl₁).1 X hX
        (hd_eq ▸ hdu.trans ((min_le_right ..).trans (min_le_left uP (uD / 3))))).1
      have hXp : X ≤ X ^ p := by
        calc
          X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
          _ ≤ X ^ p := Real.rpow_le_rpow_of_exponent_le hX hp.le
      have hElin : c * X * scaleR μ l t ≤ profileE μ t l X :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXp hc.le) hQ.le).trans hE
      have havg := contraction_average_bound μ hlpos hρ₂
        (hshrink t ht l (2 * l) ((le_max_right lJ s₀).trans hl) le_rfl) hXY
      obtain ⟨hmean, hw₂', _⟩ := contraction_slope_bounds (rfl : |w₁ / l| = d) hratio havg
      have hsum : |(w₁ + w₂) / (2 * l)| ≤ 3 * d := by
        rw [show (w₁ + w₂) / (2 * l) = (w₁ / l + w₂ / l) / 2 by field_simp]
        exact hmean.trans (by linarith only [hd])
      -- Compare all three absolute slope offsets at the same displacement scale.
      obtain ⟨htangent, hpow, _⟩ := hpower t ht
      have hdiff := (hpow d (3 * d) hd (by linarith only [hd]) h3d).2
      rw [show 3 * d / d = 3 by field_simp] at hdiff
      have hcost (s w : ℝ) (hs : 0 ≤ s) (hw : |w / s| ≤ 3 * d) :
          profileK μ t s w ≤ s * (M * secondDiff μ t d) := by
        unfold profileK
        apply mul_le_mul_of_nonneg_left _ hs
        refine (regTangent_le_mul_secondDiff_abs μ t D uD
          (fun v hv hvD => ⟨(htangent v hv hvD).2.2.1, (htangent v hv hvD).2.2.2.2.1⟩) (hw.trans
            h3d)).trans ?_
        have hmono := secondDiff_monotoneOn μ t (abs_nonneg (w / s))
          (show 0 ≤ 3 * d by positivity) hw
        calc
          _ ≤ D * secondDiff μ t (3 * d) := mul_le_mul_of_nonneg_left hmono hD.le
          _ ≤ M * secondDiff μ t d := by
            rw [show M * secondDiff μ t d = D * (D * (3 : ℝ) ^ q * secondDiff μ t d) by
              dsimp only [M]; ring]
            exact mul_le_mul_of_nonneg_left hdiff hD.le
      have hsumK : profileK μ t l w₁ + profileK μ t l w₂ + profileK μ t (2 * l) (w₁ + w₂) ≤
          4 * M * profileE μ t l X := by
        rw [profileE, ← hd_eq]
        have h₁ := hcost l w₁ hlpos.le (show d ≤ 3 * d by linarith only [hd])
        have h₂ := hcost l w₂ hlpos.le hw₂'
        have h₃ := hcost (2 * l) (w₁ + w₂) h2l.le hsum
        linarith only [h₁, h₂, h₃]
      have hεM : ε * (4 * M) ≤ c₄ / 2 := by
        have h := (lt_div_iff₀ (show 0 < 8 * M by positivity)).mp hε'
        linarith only [h]
      have hEpos : 0 ≤ profileE μ t l X :=
        (mul_nonneg (mul_nonneg hc.le (zero_lt_one.trans_le hX).le) hQ.le).trans hElin
      -- The multiplicative errors use at most half the Jensen gap.
      have hcharged : c₄ / 2 * profileE μ t l X ≤ E :=
        contraction_error_absorb hε.le hεM hEpos hJ hsumK hA₁ hA₂ hA₃
      have hlin := (mul_le_mul_of_nonneg_left hElin (by positivity : 0 ≤ c₄ / 2)).trans hcharged
      have hden : 0 < c₄ * c := mul_pos hc₄ hc
      have hXerr : X ≤ (2 / (c₄ * c)) * (E / scaleR μ l t) := by
        rw [← mul_div_assoc, le_div_iff₀ hQ]
        have hh : c₄ * c * (X * scaleR μ l t) ≤ 2 * E := by linarith only [hlin]
        calc
          X * scaleR μ l t ≤ 2 * E / (c₄ * c) := (le_div_iff₀' hden).mpr hh
          _ = 2 / (c₄ * c) * E := by ring
      calc
        X ≤ (2 / (c₄ * c)) * (E / scaleR μ l t) := hXerr
        _ ≤ C * (E / scaleR μ l t) :=
          mul_le_mul_of_nonneg_right (le_max_right ..) (div_nonneg hEn hQ.le)
        _ ≤ ρ₂ * Y + C * (1 + E / scaleR μ l t) := by
          rw [mul_add, mul_one]
          linarith only [hC, hY]
    · linarith only [lt_of_not_ge hXY, hCerr, hC]
  · linarith only [lt_of_not_ge hX, hC₁, hCerr, hY]

/-- A positive exponent satisfying both restrictions in (l:gamma), pl:3685–3688. -/
theorem exists_identity_contraction_gamma {ρ p₁ ρ₃ : ℝ}
    (hρ : 0 < ρ) (hp : -2 < p₁) (hρ₃ : ρ₃ < 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ < ρ / (10 * (p₁ + 2)) ∧ (2 : ℝ) ^ (2 * γ) * ρ₃ < 1 := by
  have hcont : Continuous (fun x : ℝ => (2 : ℝ) ^ (2 * x) * ρ₃) :=
    ((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp
      (continuous_const.mul continuous_id)).mul continuous_const
  have hopen := isOpen_lt hcont (continuous_const (y := (1 : ℝ)))
  have hzero : (0 : ℝ) ∈ {x : ℝ | (2 : ℝ) ^ (2 * x) * ρ₃ < 1} := by
    simpa only [mem_ofPred_eq, mul_zero, Real.rpow_zero, one_mul] using hρ₃
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  let B := ρ / (10 * (p₁ + 2))
  have hB : 0 < B := div_pos hρ (mul_pos (by norm_num) (by linarith only [hp]))
  let γ := min δ B / 2
  have hγ : 0 < γ := half_pos (lt_min hδ hB)
  have hγδ : γ < δ := by dsimp [γ]; linarith only [min_le_left δ B, hδ]
  have hγB : γ < B := by dsimp [γ]; linarith only [min_le_right δ B, hB]
  refine ⟨γ, hγ, hγB, hball ?_⟩
  rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hγ]

end FPPCurvature
