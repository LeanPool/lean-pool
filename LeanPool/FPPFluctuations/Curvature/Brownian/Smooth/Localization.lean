/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.GaussianWindow
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.WalkTail
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law

/-! The localization moments on a common Gaussian window, for each pair of truncation radii. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory CurvatureVariance FPPLattice
open scoped NNReal ENNReal

theorem smooth_eventually_scaleW_ge_four (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      4 ≤ scaleW μ (↑(k ^ 20 : ℕ)) t := by
  obtain ⟨c, hc, hg⟩ := scaleR_growth F hU P hP μ hμ 1 le_rfl
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / c)
  refine ⟨max 2 N, le_max_left _ _, ?_⟩
  intro k hk t ht
  have hk₂ : 2 ≤ k := (le_max_left 2 N).trans hk
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hcK : 2 ≤ c * k := (div_le_iff₀ hc).mp (hN.trans (by
    exact_mod_cast (le_max_right 2 N).trans hk)) |>.trans_eq (mul_comm _ _)
  have hpow : 1 ≤ (k : ℝ) ^ 20 := one_le_pow₀ hk₁
  have hQ := (hg t ht 1 ((k : ℝ) ^ 20) le_rfl hpow).2.2
  have hexp : ((k : ℝ) ^ 20) ^ (1 / 4 : ℝ) = (k : ℝ) ^ 5 := by
    rw [← Real.rpow_natCast_mul (zero_le_one.trans hk₁), show
      ((20 : ℕ) : ℝ) * (1 / 4) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hexp] at hQ
  rw [Nat.cast_pow, scaleW]
  have hle : (k : ℝ) ≤ (k : ℝ) ^ 5 := by simpa only [pow_one] using
    (pow_le_pow_right₀ hk₁ (show 1 ≤ 5 by decide))
  have hQ₂ := hcK.trans ((mul_le_mul_of_nonneg_left hle hc.le).trans hQ)
  nlinarith only [hQ₂]

theorem smooth_gaussMaximum_moments (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (Cσ : ℝ) (hCσ : 0 < Cσ) :
    ∃ C c θ : ℝ, 0 < C ∧ 0 < c ∧ 0 < θ ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      let W := scaleW μ (↑(k ^ 20 : ℕ)) t
      ∃ hW : 4 ≤ W, ∀ σ : ℝ, 0 < σ → σ ≤ Cσ → ∀ K : ℕ, 1 ≤ K →
      let G := P.prod (gaussIncrLaw (GridEdge K) (Real.toNNReal (σ ^ 2 / W)))
      ∀ x : ℝ, |x| ≤ 2 → ∀ R : ℝ, ∀ hR : 1 ≤ R,
        let D := fun (r : ℝ) (hr : 0 ≤ r) => smoothGaussMaximum μ (k ^ 20) t hr (by linarith : 0 ≤
          W) x
        Integrable (fun z => D R (by linarith) z ^ 2) G ∧
        ∫ z, D R (by linarith) z ^ 2 ∂G ≤ C ∧
        ∀ R' : ℝ, ∀ hRR' : R ≤ R',
          ∫ z, (D R' (by linarith) z - D R (by linarith) z) ^ 2 ∂G ≤
            C * Real.exp (-(c * R ^ θ)) := by
  have hcv : 0 < 1 / (2 * Cσ ^ 2) := by positivity
  obtain ⟨C, c, θ, hC, hc, hθ, k₀, hloc⟩ :=
    costField_localize_of_useful F hU P hP μ hμ 4 (1 / (2 * Cσ ^ 2)) 2
      (by norm_num) hcv (by norm_num) 2 (by norm_num)
  obtain ⟨k₁, hk₁, hWlarge⟩ := smooth_eventually_scaleW_ge_four F hU P hP μ hμ
  refine ⟨C, c, θ, hC, hc, hθ, max k₀ k₁, hk₁.trans (le_max_right _ _), ?_⟩
  intro k hk t ht
  dsimp only
  refine ⟨hWlarge k ((le_max_right _ _).trans hk) t ht, ?_⟩
  intro σ hσ hσC K hK x hx R hR
  let W := scaleW μ (↑(k ^ 20 : ℕ)) t
  let v := Real.toNNReal (σ ^ 2 / W)
  let ρ := gaussIncrLaw (GridEdge K) v
  have hW : 4 ≤ W := hWlarge k ((le_max_right _ _).trans hk) t ht
  have hW₁ : 1 ≤ W := (by norm_num : (1 : ℝ) ≤ 4).trans hW
  have hW' : 0 < W := zero_lt_one.trans_le hW₁
  let B (ξ : GridEdge K → ℝ) (i : ℤ) := -gridWalk ξ i
  have hB (i : ℤ) : Measurable fun ξ => B ξ i := (measurable_gridWalk i).neg
  have hB₀ (ξ : GridEdge K → ℝ) : B ξ 0 = 0 := by
    have hfalse (j : ℤ) : ¬ (0 ≤ j ∧ j < 0) := fun h => h.2.not_ge h.1
    simp [B, gridWalk, gridCoeff, hfalse]
  have htail (w : ℝ) (hw : 1 ≤ w) (u : ℝ) (hu : 1 ≤ u) :
      ρ {ξ | ∃ i : ℤ, |(i : ℝ)| ≤ w * W ∧ u * Real.sqrt w < |B ξ i|} ≤
        ENNReal.ofReal (4 * Real.exp (-(1 / (2 * Cσ ^ 2) * u ^ (2 : ℝ)))) := by
    simpa only [B, abs_neg] using smooth_gauss_window_tail K hK hW₁ hσ hσC w hw u hu
  have h := hloc k ((le_max_left _ _).trans hk) t ht ρ B hB hB₀
  rw [← Nat.cast_pow] at h
  obtain ⟨_, _, hV⟩ := h htail x hx
  let V (r : ℝ) (z : Config 1 × (GridEdge K → ℝ)) :=
    ⨅ i : {i : ℤ // |(i : ℝ)| ≤ r * W},
      costField μ (k ^ 20) t z.1 i - x * (((i : ℤ) : ℝ) / W) + B z.2 i
  have hD (r : ℝ) (hr : 0 ≤ r) (z : Config 1 × (GridEdge K → ℝ)) :
      smoothGaussMaximum μ (k ^ 20) t hr hW'.le x z = -V r z := by
    rw [smoothGaussMaximum, smooth_gridMaximum_eq_neg_iInf hW']
    congr 1
    congr 1
    funext i
    dsimp [B]
    ring
  obtain ⟨hI, hM, hdiff⟩ := hV R hR
  simp only [Real.rpow_two, sq_abs] at hI hM
  simp only [hD, neg_sq]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [V, W, ρ, v] using hI
  · simpa only [V, W, ρ, v] using hM
  · intro R' hRR'
    have hd := (hdiff R' hRR').1
    simp only [Real.rpow_two, sq_abs] at hd
    have he (a b : ℝ) : (-a - -b) ^ 2 = (a - b) ^ 2 := by ring
    simpa only [he, V, W, ρ, v] using hd

end FPPCurvature
