/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law
import LeanPool.FPPFluctuations.Curvature.Brownian.BM.Grid
import LeanPool.FPPFluctuations.Curvature.Brownian.BM.GaussianGrid
import LeanPool.FPPFluctuations.Curvature.Brownian.BM.Minimum
import LeanPool.FPPFluctuations.Curvature.Brownian.BM.Profile
import Mathlib.Basic.Real.Pointwise

/-! Conditional comparison on the rounded grid, before averaging over the continuation length. -/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance FPPLattice
open scoped NNReal ENNReal

namespace FPPCurvature

theorem bm_jValue_truncate {Ω : Type} [MeasurableSpace Ω] (P : Measure (Config 1))
    (ρ : Measure Ω) (K : Config 1 → ℤ → ℝ) (B : Ω → ℤ → ℝ)
    (W R S x : ℝ) {a : ℝ}
    (h : let V := fun (T : ℝ) (z : Config 1 × Ω) => ⨅ i : {i : ℤ // |(i : ℝ)| ≤ T * W},
        (K z.1 i - x * ((i : ℝ) / W) + B z.2 i)
      Integrable (fun z => |V R z| ^ (1 : ℝ)) (P.prod ρ) ∧
      Integrable (fun z => |V S z| ^ (1 : ℝ)) (P.prod ρ) ∧
      ∫ z, |V S z - V R z| ^ (1 : ℝ) ∂(P.prod ρ) ≤ a)
    (hK : ∀ i, Measurable fun ω => K ω i) (hB : ∀ i, Measurable fun ξ => B ξ i) :
    |jValue P ρ K B W S x - jValue P ρ K B W R x| ≤ a := by
  let V (T : ℝ) (z : Config 1 × Ω) := ⨅ i : {i : ℤ // |(i : ℝ)| ≤ T * W},
    (K z.1 i - x * ((i : ℝ) / W) + B z.2 i)
  have hm (T : ℝ) : Measurable (V T) := Measurable.iInf fun i =>
    (((hK i).comp measurable_fst).sub_const _).add ((hB i).comp measurable_snd)
  change |-(∫ z, V S z ∂(P.prod ρ)) - -(∫ z, V R z ∂(P.prod ρ))| ≤ a
  change Integrable (fun z => |V R z| ^ (1 : ℝ)) (P.prod ρ) ∧
    Integrable (fun z => |V S z| ^ (1 : ℝ)) (P.prod ρ) ∧ _ at h
  simp only [Real.rpow_one] at h
  have hi (T : ℝ) (hh : Integrable (fun z => |V T z|) (P.prod ρ)) :
      Integrable (V T) (P.prod ρ) :=
    (integrable_norm_iff (hm T).aestronglyMeasurable).mp (by simpa only [Real.norm_eq_abs] using hh)
  rw [neg_sub_neg, abs_sub_comm, ← integral_sub (hi S h.2.1) (hi R h.1)]
  exact abs_integral_le_integral_abs.trans h.2.2

theorem bm_rounded_comparison
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (k m : ℕ) (hn : 2 ≤ k ^ 20) (t x : ℝ)
    {κ R ε : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hQ : 0 < scaleR μ ((k : ℝ) ^ 20) t)
    (K K' j : ℕ) (hK' : K' ≤ K) (hj : 0 < j) (y : Fin j → ℤ)
    (hy : ∀ l, |y l| ≤ (K' : ℤ))
    (r : {i : ℤ // |(i : ℝ)| ≤ R * scaleW μ ((k : ℝ) ^ 20) t} → Fin j)
    (hr : Function.Surjective r)
    (hiK : R * scaleW μ ((k : ℝ) ^ 20) t ≤ K)
    (hraw : ∀ u : Fin j → ℝ,
      |(∫ ω, ⨅ l : Fin j, (u l +
          (corLinearExit 0 ((m * k ^ 19 : ℕ) : ℤ) (respTilt μ k t x) (y l) ω).toReal -
          (corLinearExit 0 ((m * k ^ 19 : ℕ) : ℤ) (respTilt μ k t x) 0 ω).toReal) ∂P) -
        ∫ ξ, ⨅ l : Fin j, (u l + gridWalk ξ (y l))
          ∂gaussIncrLaw (GridEdge K') (Real.toNNReal (2 * κ))| ≤
        ε * scaleR μ ((k : ℝ) ^ 20) t) :
    let W := scaleW μ ((k : ℝ) ^ 20) t
    let B := profileProcess μ k m t x
    let ν := gaussIncrLaw (GridEdge K) (Real.toNNReal (2 * κ / W))
    ∀ D₁ D₂, Integrable D₁ P → Integrable D₂ ν →
      (∀ i, Integrable (fun ω => B ω i) P) →
      (∀ ω (i : {i : ℤ // |(i : ℝ)| ≤ R * W}), |B ω i - B ω (y (r i))| ≤ D₁ ω) →
      (∀ ξ (i : {i : ℤ // |(i : ℝ)| ≤ R * W}), |gridWalk ξ i - gridWalk ξ (y (r i))| ≤ D₂ ξ) →
      |jValue P P (costField μ (k ^ 20) t) B W R x -
        jValue P (Measure.pi fun _ : GridEdge K => gaussianReal 0 (Real.toNNReal (2 * κ / W)))
          (costField μ (k ^ 20) t) (fun ξ i => gridWalk ξ i) W R x| ≤
          (∫ ω, D₁ ω ∂P) + ε + ∫ ξ, D₂ ξ ∂ν := by
  let W := scaleW μ ((k : ℝ) ^ 20) t
  let Q := scaleR μ ((k : ℝ) ^ 20) t
  have hW : W = Q ^ 2 := rfl
  let I := {i : ℤ // |(i : ℝ)| ≤ R * W}
  let : Finite I := bm_finite_height_window _
  let : Nonempty I := ⟨⟨0, by simp only [Int.cast_zero, abs_zero]; rw [hW]; positivity⟩⟩
  let : Nonempty (Fin j) := ⟨⟨0, hj⟩⟩
  let B := profileProcess μ k m t x
  let ν := gaussIncrLaw (GridEdge K) (Real.toNNReal (2 * κ / W))
  dsimp only
  intro D₁ D₂ hD₁ hD₂ hB hF hG
  let price (i : I) (ω : Config 1) := costField μ (k ^ 20) t ω i - x * ((i.val : ℝ) / W)
  have hprice (i : I) : Integrable (price i) P :=
    (bm_integrable_costField F hU P hP μ (k ^ 20) hn t i).sub (integrable_const _)
  have hwalk (i : ℤ) (hi : |i| ≤ (K : ℤ)) : Integrable (fun ξ => gridWalk ξ i) ν :=
    bm_integrable_gridWalk _ _ hi
  have hcomp (u : Fin j → ℝ) :
      |(∫ ω, ⨅ l, (u l + B ω (y l)) ∂P) -
        ∫ ξ, ⨅ l, (u l + gridWalk ξ (y l)) ∂ν| ≤ ε := by
    let g (i : ℤ) (ω : Config 1) :=
      (corLinearExit 0 ((m * k ^ 19 : ℕ) : ℤ) (respTilt μ k t x) i ω).toReal
    have hg : (∫ ξ, ⨅ l, (u l + gridWalk ξ (y l)) ∂ν) =
        (∫ ξ, ⨅ l, (Q * u l + gridWalk ξ (y l)) ∂gaussIncrLaw (GridEdge K')
          (Real.toNNReal (2 * κ))) / Q := by
      change (∫ ξ, ⨅ l, (u l + gridWalk ξ (y l)) ∂gaussIncrLaw (GridEdge K)
        (Real.toNNReal (2 * κ / W))) = _
      rw [bm_integral_gaussian_minimum hK' _ y hy u, hW,
        bm_integral_gaussian_rescale _ hQ hκ]
    have hf : (∫ ω, ⨅ l, (u l + B ω (y l)) ∂P) =
        (∫ ω, ⨅ l, (Q * u l + g (y l) ω - g 0 ω) ∂P) / Q := by
      rw [← integral_div]
      apply integral_congr_ae (ae_of_all _ fun ω => ?_)
      rw [div_eq_mul_inv, Real.iInf_mul_of_nonneg (inv_nonneg.mpr hQ.le)]
      apply iInf_congr
      intro i
      change u i + (g (y i) ω - g 0 ω) / Q = (Q * u i + g (y i) ω - g 0 ω) * Q⁻¹
      have hQ₀ : Q ≠ 0 := hQ.ne'
      rw [mul_comm Q (u i)]
      simp only [div_eq_mul_inv, sub_mul, add_mul, mul_assoc, mul_inv_cancel₀ hQ₀, mul_one]
      ring
    rw [hg, hf, ← sub_div, abs_div, abs_of_pos hQ, div_le_iff₀ hQ]
    exact hraw (Q * u ·)
  have hh := bm_integral_compare_rounded P P ν r hr price
    (fun i ω => B ω i) (fun i ξ => gridWalk ξ i)
    (fun l ω => B ω (y l)) (fun l ξ => gridWalk ξ (y l)) hprice
    (fun i : I => hB i) (fun i : I => hwalk i (by exact_mod_cast i.property.trans hiK))
    (fun l => hB (y l)) (fun l => hwalk (y l) ((hy l).trans (by exact_mod_cast hK')))
    D₁ D₂ hD₁ hD₂ (ae_of_all _ hF) (ae_of_all _ hG) hcomp
  unfold jValue
  rw [neg_sub_neg, abs_sub_comm]
  exact hh

theorem bm_abs_layer_average_le {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ) (g a : ℝ)
    (h : ∀ m ∈ Finset.Ico M (2 * M), |f m - g| ≤ a) :
    |(M : ℝ)⁻¹ * (∑ m ∈ Finset.Ico M (2 * M), f m) - g| ≤ a := by
  have hcard : (Finset.Ico M (2 * M)).card = M := by rw [Nat.card_Ico]; omega
  have hM₀ : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [show (M : ℝ)⁻¹ * (∑ m ∈ Finset.Ico M (2 * M), f m) - g =
    (M : ℝ)⁻¹ * (∑ m ∈ Finset.Ico M (2 * M), (f m - g)) by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hM₀, one_mul], abs_mul, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (M : ℝ)⁻¹ * (∑ m ∈ Finset.Ico M (2 * M), |f m - g|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (M : ℝ)⁻¹ * (∑ _m ∈ Finset.Ico M (2 * M), a) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc, inv_mul_cancel₀ hM₀,
      one_mul]

end FPPCurvature
