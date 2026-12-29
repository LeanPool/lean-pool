/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Pin
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Free
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Orientation
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Rates
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Shape
import LeanPool.FPPFluctuations.Lattice.PowWidth.Regularity
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-! Probability estimates for the location of the starts optimizing the reversed tilts. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- Each of the two tilted linear problems has a minimizing start on the
prescribed side with a probability error uniform in the heights and tilts. -/
theorem pow_endpoint_measure_wrong_start
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ (a j : ℤ) (p lam σ : ℝ),
      |p| ≤ μ.val (pt2 0 1) - 4 * κ → (Real.log n) ^ (-4 : ℝ) ≤ lam →
      lam ≤ min κ (1 / 2) → (σ = 1 ∨ σ = -1) →
      |((a : ℝ) - j) / n| ≤ 13 / 8 →
      |deriv (slopeCost μ) (((a : ℝ) - j) / n) - p| ≤ lam / 6 →
      let q := p - σ * lam / 2
      P {ω | ¬ ∃ k : ℤ, 0 < σ * ((k : ℝ) - j) ∧
        powLinearCost n q a ω = ((powEndpointTime n ω k a + q * ((k : ℝ) - a) : ℝ) : EReal)} ≤
        ENNReal.ofReal (B * (n : ℝ)⁻¹ ^ (2 : ℕ)) := by
  obtain ⟨B₀, hB₀, hlow⟩ := pow_endpoint_uniform_lower F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ
  obtain ⟨B₁, hB₁, hupp⟩ := pow_endpoint_strip_upper F hexp hatom P hP μ hμ hC1
  obtain ⟨hd, H, hH, hHolder⟩ := pow_slopeCost_deriv_holder μ hC1
  obtain ⟨c, hc, hc₁, hshape⟩ := pow_endpoint_tilt_competitor μ hd hH hHolder
  obtain ⟨R, _, hside⟩ := pow_endpoint_attained_on_side μ hκ hB₁.le
  let V := μ.val (pt2 0 1)
  have hV : 0 ≤ V := apply_nonneg _ _
  let M := (1 + (R : ℝ)) ^ (4 / 5 : ℝ) + B₁
  let K := M + 2 * V
  have hK : 0 < K := by dsimp [K, M]; positivity
  have hcut : ∀ᶠ r : ℝ in atTop, r ^ (-1 / 5 : ℝ) ≤ κ :=
    by simpa only [neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually (eventually_le_nhds hκ)
  obtain ⟨S, hS⟩ := eventually_atTop.mp hcut
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  refine ⟨B₀ + B₁, add_pos_of_nonneg_of_pos hB₀ hB₁, ?_⟩
  filter_upwards [eventually_ge_atTop (8 : ℕ), hn.eventually_ge_atTop S,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 1,
    hlow, hupp, pow_endpoint_eventually_advantage hc hK] with n hn₈ hnS hlog hlo hhi hbudget
  intro a j p lam σ hp hlam hlam₁ hσ hs hdp
  let q := p - σ * lam / 2
  let s := ((a : ℝ) - j) / n
  let v := s - σ * c * lam ^ (4 : ℕ)
  let Δ := (n : ℝ) * c * lam ^ (5 : ℕ) / 4 - 2 * V
  have hn₈' : (8 : ℝ) ≤ n := by exact_mod_cast hn₈
  have hn₀ : (0 : ℝ) < n := by linarith only [hn₈']
  have hn₁ : (1 : ℝ) ≤ n := by linarith only [hn₈']
  have hlam₀ : 0 < lam := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog) _).trans_le hlam
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hq : |q| ≤ V - 3 * κ := by
    have ht := abs_sub p (σ * lam / 2)
    rw [abs_div, abs_mul, hσabs, abs_of_pos hlam₀,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), one_mul] at ht
    dsimp only [q, V]
    linarith only [ht, hp, hlam₁.trans (min_le_left _ _), hκ]
  have hv : |v| ≤ 7 / 4 := by
    have hl := pow_le_pow_left₀ hlam₀.le (hlam₁.trans (min_le_right _ _)) 4
    have ht := abs_sub s (σ * c * lam ^ (4 : ℕ))
    rw [abs_mul, abs_mul, hσabs, abs_of_pos hc, one_mul,
      abs_of_nonneg (pow_nonneg hlam₀.le _)] at ht
    have hmul := mul_le_mul hc₁ hl (pow_nonneg hlam₀.le _) (by norm_num : (0 : ℝ) ≤ 1)
    change |v| ≤ |s| + c * lam ^ 4 at ht
    change |s| ≤ 13 / 8 at hs
    norm_num at hmul
    linarith only [ht, hs, hmul]
  obtain ⟨k₀, hk₀, hround⟩ := pow_endpoint_round_tilt μ hn₈ a (hq.trans (by linarith only [hκ])) hv
  have hcut' (r : ℝ) (hr : (n : ℝ) ≤ r) : r ^ (4 / 5 : ℝ) ≤ κ * r := by
    have hr₀ := hn₀.trans_le hr
    have ht := mul_le_mul_of_nonneg_right (hS r (hnS.trans hr)) hr₀.le
    rw [← Real.rpow_add_one hr₀.ne'] at ht
    simpa only [show (-1 / 5 : ℝ) + 1 = 4 / 5 by norm_num] using ht
  have hΔ : M * (n : ℝ) ^ (4 / 5 : ℝ) < Δ := by
    have he := mul_le_mul_of_nonneg_left (Real.one_le_rpow hn₁ (by norm_num : (0 : ℝ) ≤ 4 / 5))
      (show 0 ≤ 2 * V by positivity)
    have hh := hbudget lam hlam
    dsimp only [K] at hh
    dsimp only [Δ]
    nlinarith only [hh, he]
  have hgap (k : ℤ) (hk : 0 ≤ σ * ((j : ℝ) - k)) :
      n * slopeCost μ (((a : ℝ) - k₀) / n) + q * ((k₀ : ℝ) - a) + Δ ≤
        n * slopeCost μ (((a : ℝ) - k) / n) + q * ((k : ℝ) - a) := by
    let x := ((a : ℝ) - k) / n
    have hx : 0 ≤ σ * (x - s) := by
      have hh : σ * (x - s) = σ * ((j : ℝ) - k) / n := by
        dsimp [x, s]
        ring
      rw [hh]
      exact div_nonneg hk hn₀.le
    have hsh := hshape hlam₀ hσ hdp x hx
    change slopeCost μ v - q * v + c * lam ^ (5 : ℕ) / 4 ≤ slopeCost μ x - q * x at hsh
    have hh := mul_le_mul_of_nonneg_left hsh hn₀.le
    have he : (n : ℝ) * (slopeCost μ x - q * x) =
        n * slopeCost μ x + q * ((k : ℝ) - a) := by dsimp [x]; field_simp; ring
    rw [he] at hh
    change _ ≤ n * slopeCost μ x + _
    dsimp only [Δ]
    linarith only [hround, show (n : ℝ) * (slopeCost μ v - q * v + c * lam ^ (5 : ℕ) / 4) =
      n * (slopeCost μ v - q * v) + n * c * lam ^ (5 : ℕ) / 4 by ring, hh]
  let L := {ω | ∃ k : ℤ, powEndpointTime n ω k a <
    n * slopeCost μ (((a : ℝ) - k) / n) - (n + |(a : ℝ) - k|) ^ (4 / 5 : ℝ)}
  let U := {ω | n * slopeCost μ (((a : ℝ) - k₀) / n) + B₁ * (n : ℝ) ^ (4 / 5 : ℝ) <
    powEndpointTime n ω k₀ a}
  have hsub : {ω | ¬ ∃ k : ℤ, 0 < σ * ((k : ℝ) - j) ∧ powLinearCost n q a ω =
        ((powEndpointTime n ω k a + q * ((k : ℝ) - a) : ℝ) : EReal)} ⊆ L ∪ U := by
    intro ω hw
    by_contra hb
    exact hw (hside hn₈ ω a j k₀ hq hk₀ hcut' (fun k => le_of_not_gt (fun h => hb (Or.inl ⟨k, h⟩)))
      (le_of_not_gt (fun h => hb (Or.inr h))) hgap hΔ)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (hlo.2 a) (hhi.2 k₀ a hk₀)).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

end FPPLattice
